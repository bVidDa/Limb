import Theory.EndoClassesCore

/-!
Decidable O(|table|) DAG verifier, `Early` (`wEarly`) capture certification, and ASCII wire
parser for tag `BEndo` (pure beta, zero eta, zero Mathlib, zero `sorry`, zero `partial`).
Wire format (single line, space-separated ASCII tokens):
  `BEndo <bits> <nVals> <val_0> ... <val_{nVals-1}> <nSteps> <step_0> ... <step_{nSteps-1}> <rootVal> <rootWit>`
-/
namespace Limb.Theory.EndoClasses
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Church Limb.Theory.SimpleTypes Limb.Theory.DecoratedChurch

-- ============================================================================
-- 1. Positive Church Numerals & Early-Capture Extraction (`extractCaps`)
-- ============================================================================

def isPosChurchBody : Term → Nat → Bool
  | app (var 1) rest, n => isPosChurchBody rest (n + 1)
  | var 0, n => decide (0 < n)
  | _, _ => false

theorem isPosChurchBody_sound (t : Term) (n : Nat) (h : isPosChurchBody t n = true) :
    ∃ m, 0 < n + m ∧ t = iter m (var 1) (var 0) := by
  induction t generalizing n with
  | var i => cases i with | zero => simp only [isPosChurchBody, decide_eq_true_eq] at h; exact ⟨0, by omega, rfl⟩ | succ _ => cases h
  | lam _ => cases h
  | app f _ _ ihr =>
    cases f with
    | var i =>
      cases i with
      | zero => cases h
      | succ j =>
        cases j with
        | zero => obtain ⟨m, hm, hr⟩ := ihr (n + 1) h; exact ⟨m + 1, by omega, by rw [iter, hr]⟩
        | succ _ => cases h
    | _ => cases h

def isPosChurch : Term → Bool | lam (lam b) => isPosChurchBody b 0 | _ => false

theorem isPosChurch_sound {t : Term} (h : isPosChurch t = true) : ∃ n, 0 < n ∧ t = num n := by
  cases t with
  | lam b => cases b with | lam c => obtain ⟨m, hm, rfl⟩ := isPosChurchBody_sound c 0 h; exact ⟨m, by omega, rfl⟩ | _ => cases h
  | _ => cases h

theorem psub_num (σ : Nat → Term) (n : Nat) : psub σ (num n) = num n := by
  suffices ∀ m τ, τ 0 = var 0 → τ 1 = var 1 → psub τ (iter m (var 1) (var 0)) = iter m (var 1) (var 0) by
    unfold num; simp only [psub]; congr 1; congr 1; exact this n (shiftSub (shiftSub σ)) rfl rfl
  intro m τ h0 h1; induction m with | zero => exact h0 | succ _ ih => simp only [iter, psub, h1, ih]

/-- Extract subterms captured by the `Early` closure policy comparing original body `u` to transformed `u'`. -/
def extractCaps : Nat → Term → Term → List Term → Option (List Term)
  | d, var i, var j, acc =>
    if i < d then (if i == j then some acc else none)
    else if j == d + acc.length then some (acc ++ [dropBelow d 0 (var i)])
    else none
  | d, lam b, lam b', acc => extractCaps (d + 1) b b' acc
  | d, app f a, app f' a', acc =>
    match extractCaps d f f' acc with
    | some acc1 => extractCaps d a a' acc1
    | none => none
  | d, u, var j, acc =>
    if !hasFreeRange 0 d u && j == d + acc.length then some (acc ++ [dropBelow d 0 u]) else none
  | _, _, _, _ => none

theorem extractCaps_cap_eq (d : Nat) (u : Term) (acc : List Term) (hf : hasFreeRange 0 d u = false)
    (σ τ : Nat → Term) (hτ : τ acc.length = psub σ (dropBelow d 0 u)) :
    psub (shiftSubN d σ) u = psub (shiftSubN d τ) (var (d + acc.length)) := by
  have hu : liftN d (dropBelow d 0 u) = u := by
    rw [← liftAt_zero_eq_liftN]; exact liftAt_dropBelow d 0 u hf
  calc psub (shiftSubN d σ) u
      = psub (shiftSubN d σ) (liftN d (dropBelow d 0 u)) := by rw [hu]
    _ = liftN d (psub σ (dropBelow d 0 u)) := psub_shiftSubN_liftN d σ _
    _ = liftN d (τ acc.length) := by rw [hτ]
    _ = psub (shiftSubN d τ) (var (d + acc.length)) := by simp only [psub, shiftSubN_ge]

theorem extractCaps_sound (d : Nat) (u u' : Term) (acc out : List Term)
    (h : extractCaps d u u' acc = some out) :
    acc.length ≤ out.length ∧ (∀ i, i < acc.length → out[i]? = acc[i]?) ∧
    ∀ (σ τ : Nat → Term),
      (∀ k w, acc.length ≤ k → out[k]? = some w → τ k = psub σ w) →
      psub (shiftSubN d σ) u = psub (shiftSubN d τ) u' := by
  induction u generalizing d u' acc out with
  | var i =>
    cases u' with
    | var j =>
      simp only [extractCaps] at h
      split at h
      · rename_i hlt; split at h
        · rename_i hij; have heq := eq_of_beq hij; simp only [Option.some.injEq] at h; subst heq h
          exact ⟨Nat.le_refl _, fun _ _ => rfl, fun σ τ _ => by simp only [psub, shiftSubN_lt d σ hlt, shiftSubN_lt d τ hlt]⟩
        · cases h
      · rename_i hge; split at h
        · rename_i hj; have heq := eq_of_beq hj; simp only [Option.some.injEq] at h; subst heq h
          refine ⟨by simp, fun k hk => by rw [List.getElem?_append_left hk], fun σ τ hτ => ?_⟩
          have hf : hasFreeRange 0 d (var i) = false := by simp only [hasFreeRange, decide_eq_false_iff_not]; omega
          have hget : (acc ++ [dropBelow d 0 (var i)])[acc.length]? = some (dropBelow d 0 (var i)) := by simp
          exact extractCaps_cap_eq d (var i) acc hf σ τ (hτ acc.length _ (Nat.le_refl _) hget)
        · cases h
    | _ => simp [extractCaps] at h
  | lam b ih =>
    cases u' with
    | lam b' =>
      obtain ⟨hlen, hpre, heq⟩ := ih (d + 1) b' acc out h
      refine ⟨hlen, hpre, fun σ τ hτ => ?_⟩
      simp only [psub]; exact congrArg lam (heq σ τ hτ)
    | var j =>
      simp only [extractCaps] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        simp only [Option.some.injEq] at h; subst h; rcases hc with ⟨hf, rfl⟩
        refine ⟨by simp, fun k hk => by rw [List.getElem?_append_left hk], fun σ τ hτ => ?_⟩
        exact extractCaps_cap_eq d (lam b) acc hf σ τ (hτ acc.length _ (Nat.le_refl _) (by simp))
      · cases h
    | app _ _ => simp [extractCaps] at h
  | app f a ihf iha =>
    cases u' with
    | app f' a' =>
      simp only [extractCaps] at h
      cases h1 : extractCaps d f f' acc with
      | none => simp [h1] at h
      | some acc1 =>
        simp only [h1] at h
        obtain ⟨hl1, hp1, heq1⟩ := ihf d f' acc acc1 h1
        obtain ⟨hl2, hp2, heq2⟩ := iha d a' acc1 out h
        refine ⟨Nat.le_trans hl1 hl2, fun k hk => (hp2 k (Nat.lt_of_lt_of_le hk hl1)).trans (hp1 k hk), fun σ τ hτ => ?_⟩
        have hτ1 : ∀ k w, acc.length ≤ k → acc1[k]? = some w → τ k = psub σ w := fun k w hk hget => by
          have hk1 : k < acc1.length := by
            by_cases hc : k < acc1.length; exact hc; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          exact hτ k w hk ((hp2 k hk1).trans hget)
        have hτ2 : ∀ k w, acc1.length ≤ k → out[k]? = some w → τ k = psub σ w :=
          fun k w hk hget => hτ k w (Nat.le_trans hl1 hk) hget
        simp only [psub, heq1 σ τ hτ1, heq2 σ τ hτ2]
    | var j =>
      simp only [extractCaps] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        simp only [Option.some.injEq] at h; subst h; rcases hc with ⟨hf, rfl⟩
        refine ⟨by simp, fun k hk => by rw [List.getElem?_append_left hk], fun σ τ hτ => ?_⟩
        exact extractCaps_cap_eq d (app f a) acc hf σ τ (hτ acc.length _ (Nat.le_refl _) (by simp))
      · cases h
    | lam _ => simp [extractCaps] at h

-- ============================================================================
-- 2. Proof State & Evaluation Witnesses (`Lazy`, `Constant`, `Early`, `Sub`)
-- ============================================================================

structure State where
  norm : Std.HashMap Nat Unit
  sub  : Std.HashMap (Nat × Nat) Unit
  app  : Std.HashMap (Nat × Nat) Nat

def State.Sound (vals : Array ValSpec) (st : State) : Prop :=
  (∀ v, st.norm.contains v = true → ClsNorm (sem vals v)) ∧
  (∀ u v, st.sub.contains (u, v) = true → SubCls (sem vals u) (sem vals v)) ∧
  (∀ f x y, st.app[(f, x)]? = some y → ClsApp (sem vals f) (sem vals x) (sem vals y))

inductive EvalWit where
  | wVar (i : Nat)
  | wNum (id : Nat)
  | wTop (id : Nat)
  | wConst (id : Nat) (bodyWit : EvalWit)
  | wLam (id : Nat)
  | wEarly (id : Nat) (capWits : List EvalWit)
  | wApp (fw aw : EvalWit) (res : Nat)
  | wSub (inner : EvalWit) (toId : Nat)

mutual
def checkEval (vals : Array ValSpec) (st : State) (env : List Nat) : Term → EvalWit → Option Nat
  | var i, .wVar j => if i == j then env[i]? else none
  | t, .wNum id => if isPosChurch t && vals[id]? == some .num then some id else none
  | _, .wTop id => if vals[id]? == some .top then some id else none
  | lam b, .wConst id bw =>
    match vals[id]? with
    | some (.const inner) =>
      if !hasFreeAt 0 b then
        match checkEval vals st env (dropVar 0 b) bw with
        | some c => if c == inner then some id else none
        | none => none
      else none
    | _ => none
  | lam b, .wLam id =>
    match vals[id]? with
    | some (.lam b' cenv) =>
      if b == b' && cenv.length ≤ env.length && env.take cenv.length == cenv then some id else none
    | _ => none
  | lam b, .wEarly id capWits =>
    match vals[id]? with
    | some (.lam b' cenv) =>
      match extractCaps 1 b b' [] with
      | some caps => if checkEvalCaps vals st env caps cenv capWits then some id else none
      | none => none
    | _ => none
  | app f a, .wApp fw aw res =>
    match checkEval vals st env f fw, checkEval vals st env a aw with
    | some fv, some av => if st.app[(fv, av)]? == some res then some res else none
    | _, _ => none
  | t, .wSub inner toId =>
    match checkEval vals st env t inner with
    | some fromId => if st.sub.contains (fromId, toId) then some toId else none
    | none => none
  | _, _ => none

def checkEvalCaps (vals : Array ValSpec) (st : State) (env : List Nat) :
    List Term → List Nat → List EvalWit → Bool
  | [], [], [] => true
  | t :: ts, c :: cs, w :: ws =>
    (checkEval vals st env t w == some c) && checkEvalCaps vals st env ts cs ws
  | _, _, _ => false
end

mutual
theorem checkEval_sound (vals : Array ValSpec) (hwf : valsWf vals = true) (st : State)
    (hst : st.Sound vals) (env : List Nat) (t : Term) (w : EvalWit) (id : Nat)
    (h : checkEval vals st env t w = some id) :
    ∀ σ : Nat → Term, (∀ i v, env[i]? = some v → sem vals v (σ i)) → sem vals id (psub σ t) := by
  cases w with
  | wVar j =>
    cases t with
    | var i => simp only [checkEval] at h; split at h; intro σ hσ; exact hσ i id h; cases h
    | _ => cases h
  | wNum nid =>
    simp only [checkEval] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨n, hn, rfl⟩ := isPosChurch_sound hc.1
      intro σ _; rw [psub_num, sem, hc.2]; exact ⟨n, hn, .refl _⟩
    · cases h
  | wTop tid =>
    simp only [checkEval] at h; split at h
    · rename_i ht; simp only [beq_iff_eq] at ht; simp only [Option.some.injEq] at h; subst h
      intro σ _; rw [sem_top vals ht]; trivial
    · cases h
  | wConst cid bw =>
    cases t with
    | lam b =>
      simp only [checkEval] at h
      cases hg : vals[cid]? with
      | none => simp [hg] at h
      | some v =>
        cases v with
        | const inner =>
          simp only [hg] at h; split at h
          · rename_i hfree
            cases hb : checkEval vals st env (dropVar 0 b) bw with
            | none => simp [hb] at h
            | some c =>
              simp only [hb] at h; split at h
              · rename_i hci; have hceq := eq_of_beq hci; simp only [Option.some.injEq] at h; subst h hceq
                have hw := wf_of_get vals hwf hg; simp only [ValSpec.wf, decide_eq_true_eq] at hw
                intro σ hσ
                have hinner := checkEval_sound vals hwf st hst env (dropVar 0 b) bw c hb σ hσ
                have hld := lift_dropVar 0 b (by simpa using hfree)
                rw [sem_const vals hg hw]; refine ⟨psub σ (dropVar 0 b), hinner, ?_⟩
                simp only [psub]; rw [← psub_lift_zero σ (dropVar 0 b), hld]; exact .refl _
              · cases h
          · cases h
        | _ => simp [hg] at h
    | _ => cases h
  | wLam lid =>
    cases t with
    | lam b =>
      simp only [checkEval] at h
      cases hg : vals[lid]? with
      | none => simp [hg] at h
      | some v =>
        cases v with
        | lam b' cenv =>
          simp only [hg] at h; split at h
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨rfl, _⟩, htake⟩ := hc; simp only [Option.some.injEq] at h; subst h
            intro σ hσ; rw [sem_lam_eq vals hwf hg]; refine ⟨σ, fun i C hi => ?_, .refl _⟩
            rw [List.getElem?_map] at hi
            cases he : cenv[i]? with
            | none => simp [he] at hi
            | some e =>
              simp only [he, Option.map_some, Option.some.injEq] at hi; subst hi
              have hilt : i < cenv.length := by
                by_cases hlt : i < cenv.length; exact hlt; rw [List.getElem?_eq_none (by omega)] at he; cases he
              have ht : (env.take cenv.length)[i]? = some e := by rwa [htake]
              rw [List.getElem?_take_of_lt hilt] at ht; exact hσ i e ht
          · cases h
        | _ => simp [hg] at h
    | _ => cases h
  | wEarly lid capWits =>
    cases t with
    | lam b =>
      simp only [checkEval] at h
      cases hg : vals[lid]? with
      | none => simp [hg] at h
      | some v =>
        cases v with
        | lam b' cenv =>
          simp only [hg] at h
          cases hex : extractCaps 1 b b' [] with
          | none => simp [hex] at h
          | some caps =>
            simp only [hex] at h; split at h
            · rename_i hcaps; simp only [Option.some.injEq] at h; subst h
              intro σ hσ
              have hcl := checkEvalCaps_sound vals hwf st hst env caps cenv capWits hcaps σ hσ
              obtain ⟨_, _, heq⟩ := extractCaps_sound 1 b b' [] caps hex
              let τ : Nat → Term := fun k => match caps[k]? with | some w => psub σ w | none => var 0
              have hbody : psub (shiftSub σ) b = psub (shiftSub τ) b' :=
                heq σ τ (fun k w _ hw => by simp [τ, hw])
              rw [sem_lam_eq vals hwf hg]; refine ⟨τ, fun i C hi => ?_, ?_⟩
              · rw [List.getElem?_map] at hi
                cases he : cenv[i]? with
                | none => simp [he] at hi
                | some e =>
                  simp only [he, Option.map_some, Option.some.injEq] at hi; subst hi
                  obtain ⟨w, hw, hsem⟩ := hcl i e he
                  simpa [τ, hw] using hsem
              · simp only [psub, hbody]; exact .refl _
            · cases h
        | _ => simp [hg] at h
    | _ => cases h
  | wApp fw aw res =>
    cases t with
    | app f a =>
      simp only [checkEval] at h
      cases hf : checkEval vals st env f fw with
      | none => simp [hf] at h
      | some fv =>
        cases ha : checkEval vals st env a aw with
        | none => simp [hf, ha] at h
        | some av =>
          simp only [hf, ha] at h; split at h
          · rename_i happ; simp only [Option.some.injEq] at h; subst h
            intro σ hσ
            exact hst.2.2 fv av res (eq_of_beq happ) _ _
              (checkEval_sound vals hwf st hst env f fw fv hf σ hσ)
              (checkEval_sound vals hwf st hst env a aw av ha σ hσ)
          · cases h
    | _ => cases h
  | wSub inner toId =>
    simp only [checkEval] at h
    cases hi : checkEval vals st env t inner with
    | none => simp [hi] at h
    | some fromId =>
      simp only [hi] at h; split at h
      · rename_i hsub; simp only [Option.some.injEq] at h; subst h
        intro σ hσ; exact hst.2.1 fromId toId hsub _ (checkEval_sound vals hwf st hst env t inner fromId hi σ hσ)
      · cases h

theorem checkEvalCaps_sound (vals : Array ValSpec) (hwf : valsWf vals = true) (st : State)
    (hst : st.Sound vals) (env : List Nat) (ts : List Term) (cs : List Nat) (ws : List EvalWit)
    (h : checkEvalCaps vals st env ts cs ws = true) :
    ∀ σ : Nat → Term, (∀ i v, env[i]? = some v → sem vals v (σ i)) →
      ∀ (k e : Nat), cs[k]? = some e → ∃ w, ts[k]? = some w ∧ sem vals e (psub σ w) := by
  cases ws with
  | nil =>
    cases ts <;> cases cs <;> simp only [checkEvalCaps] at h
    · intro _ _ k e hk; simp at hk
    all_goals cases h
  | cons w rest =>
    cases ts with
    | nil => cases cs <;> cases h
    | cons t ts' =>
      cases cs with
      | nil => cases h
      | cons c cs' =>
        simp only [checkEvalCaps, Bool.and_eq_true, beq_iff_eq] at h
        intro σ hσ k e hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
          exact ⟨t, rfl, checkEval_sound vals hwf st hst env t w c h.1 σ hσ⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hk
          exact checkEvalCaps_sound vals hwf st hst env ts' cs' rest h.2 σ hσ j e hk
end

-- ============================================================================
-- 3. O(1) Proof-Table Step Checker & Soundness (`verifyEndoCert`)
-- ============================================================================

inductive Step where
  | normBase (v : Nat)
  | normConst (v b : Nat)
  | normLam (v s y : Nat)
  | normInterL (v a : Nat)
  | normUnion (v a b : Nat)
  | subRefl (v : Nat)
  | subTrans (u v w : Nat)
  | subToAny (v a : Nat)
  | subToTop (v t : Nat)
  | subSinkArr (s arrId d s' : Nat)
  | subArrCongr (u v d1 c1 d2 c2 : Nat)
  | subLamIter (u v : Nat)
  | subSinkCollapse (v a s : Nat)
  | subArrIntro (v arrId d c r s : Nat)
  | subInterL (u a b : Nat)
  | subInterR (u a b : Nat)
  | subInterIntro (u v a b : Nat)
  | subUnionL (u a b : Nat)
  | subUnionR (u a b : Nat)
  | subUnionElim (u c a b : Nat)
  | appSink (s x : Nat)
  | appNumNum (n : Nat)
  | appNumIter (n x p : Nat)
  | appNumIterSelf (n p : Nat)
  | appConst (f b x : Nat)
  | appArr (f d c x : Nat)
  | appSub (f x f' x' y' y : Nat)
  | appIter (p g x y z gz : Nat)
  | appLam (f x y : Nat) (wit : EvalWit)
  | appUnionL (u x y a b ya yb : Nat)
  | appUnionR (f u y a b ya yb : Nat)

def hasVar0Val (vals : Array ValSpec) (st : State) (s d : Nat) : Bool :=
  (vals[d]? == some .sink) || (vals[d]? == some .any) || (vals[d]? == some .top) ||
    ((vals[s]? == some .sink) && st.sub.contains (s, d))

theorem hasVar0Val_sound (vals : Array ValSpec) (st : State) (hst : st.Sound vals) {s d : Nat}
    (h : hasVar0Val vals st s d = true) : sem vals d (var 0) := by
  unfold hasVar0Val at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((hs | ha) | ht) | ⟨hs, hsub⟩
  · rw [sem, hs]; exact var_in_ClsS 0
  · rw [sem, ha]; exact (var_in_ClsS 0).1
  · rw [sem, ht]; trivial
  · exact hst.2.1 s d hsub (var 0) (by rw [sem, hs]; exact var_in_ClsS 0)

def setNorm (st : State) (v : Nat) : State := { st with norm := st.norm.insert v () }
def addSub (st : State) (u v : Nat) : State := { st with sub := st.sub.insert (u, v) () }
def addApp (st : State) (f x y : Nat) : State := { st with app := st.app.insert (f, x) y }

def checkStep (vals : Array ValSpec) (st : State) : Step → Option State
  | .normBase v => match vals[v]? with | some .num | some .sink | some .any | some (.arr _ _) => some (setNorm st v) | _ => none
  | .normConst v b => if vals[v]? == some (.const b) && st.norm.contains b then some (setNorm st v) else none
  | .normLam v s y => if isLamSpec vals v && vals[s]? == some .sink && st.app[(v, s)]? == some y && st.norm.contains y then some (setNorm st v) else none
  | .normInterL v a => match vals[v]? with | some (.inter a' _) => if a == a' && st.norm.contains a then some (setNorm st v) else none | _ => none
  | .normUnion v a b => if vals[v]? == some (.union a b) && st.norm.contains a && st.norm.contains b then some (setNorm st v) else none
  | .subRefl v => some (addSub st v v)
  | .subTrans u v w => if st.sub.contains (u, v) && st.sub.contains (v, w) then some (addSub st u w) else none
  | .subToAny v a => if vals[a]? == some .any && st.norm.contains v then some (addSub st v a) else none
  | .subToTop v t => if vals[t]? == some .top then some (addSub st v t) else none
  | .subSinkArr s arrId d s' => if vals[s]? == some .sink && vals[arrId]? == some (.arr d s') && vals[s']? == some .sink && st.norm.contains d then some (addSub st s arrId) else none
  | .subArrCongr u v d1 c1 d2 c2 => if vals[u]? == some (.arr d1 c1) && vals[v]? == some (.arr d2 c2) && st.sub.contains (d2, d1) && st.sub.contains (c1, c2) then some (addSub st u v) else none
  | .subLamIter u v => if isLamSpec vals u && vals[v]? == some (.iter u) then some (addSub st u v) else none
  | .subSinkCollapse v a s => if isLamSpec vals v && vals[a]? == some .any && vals[s]? == some .sink && st.app[(v, a)]? == some s then some (addSub st v s) else none
  | .subArrIntro v arrId d c r s => if isLamSpec vals v && vals[arrId]? == some (.arr d c) && hasVar0Val vals st s d && st.norm.contains c && st.app[(v, d)]? == some r && st.sub.contains (r, c) then some (addSub st v arrId) else none
  | .subInterL u a b => if vals[u]? == some (.inter a b) then some (addSub st u a) else none
  | .subInterR u a b => if vals[u]? == some (.inter a b) then some (addSub st u b) else none
  | .subInterIntro u v a b => if vals[v]? == some (.inter a b) && st.sub.contains (u, a) && st.sub.contains (u, b) then some (addSub st u v) else none
  | .subUnionL u a b => if vals[u]? == some (.union a b) then some (addSub st a u) else none
  | .subUnionR u a b => if vals[u]? == some (.union a b) then some (addSub st b u) else none
  | .subUnionElim u c a b => if vals[u]? == some (.union a b) && st.sub.contains (a, c) && st.sub.contains (b, c) then some (addSub st u c) else none
  | .appSink s x => if vals[s]? == some .sink && st.norm.contains x then some (addApp st s x s) else none
  | .appNumNum n => if vals[n]? == some .num then some (addApp st n n n) else none
  | .appNumIter n x p => if vals[n]? == some .num && vals[p]? == some (.iter x) then some (addApp st n x p) else none
  | .appNumIterSelf n p => match vals[p]? with | some (.iter _) => if vals[n]? == some .num then some (addApp st n p p) else none | _ => none
  | .appConst f b x => if vals[f]? == some (.const b) then some (addApp st f x b) else none
  | .appArr f d c x => if vals[f]? == some (.arr d c) && st.sub.contains (x, d) then some (addApp st f x c) else none
  | .appSub f x f' x' y' y => if st.sub.contains (f, f') && st.sub.contains (x, x') && st.app[(f', x')]? == some y' && st.sub.contains (y', y) then some (addApp st f x y) else none
  | .appIter p g x y z gz => if vals[p]? == some (.iter g) && z < vals.size && st.app[(g, x)]? == some y && st.sub.contains (y, z) && st.app[(g, z)]? == some gz && st.sub.contains (gz, z) then some (addApp st p x z) else none
  | .appLam f x y wit => match vals[f]? with | some (.lam body env) => if checkEval vals st (x :: env) body wit == some y then some (addApp st f x y) else none | _ => none
  | .appUnionL u x y a b ya yb => if vals[u]? == some (.union a b) && st.app[(a, x)]? == some ya && st.sub.contains (ya, y) && st.app[(b, x)]? == some yb && st.sub.contains (yb, y) then some (addApp st u x y) else none
  | .appUnionR f u y a b ya yb => if vals[u]? == some (.union a b) && st.app[(f, a)]? == some ya && st.sub.contains (ya, y) && st.app[(f, b)]? == some yb && st.sub.contains (yb, y) then some (addApp st f u y) else none

theorem setNorm_sound {vals : Array ValSpec} {st : State} (hst : st.Sound vals) {v : Nat}
    (hv : ClsNorm (sem vals v)) : (setNorm st v).Sound vals := by
  refine ⟨fun u hu => ?_, hst.2.1, hst.2.2⟩
  simp only [setNorm, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with rfl | hold; exact hv; exact hst.1 u hold

theorem addSub_sound {vals : Array ValSpec} {st : State} (hst : st.Sound vals) {u v : Nat}
    (huv : SubCls (sem vals u) (sem vals v)) : (addSub st u v).Sound vals := by
  refine ⟨hst.1, fun a b hab => ?_, hst.2.2⟩
  simp only [addSub, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | hold; exact huv; exact hst.2.1 a b hold

theorem addApp_sound {vals : Array ValSpec} {st : State} (hst : st.Sound vals) {f x y : Nat}
    (hfxy : ClsApp (sem vals f) (sem vals x) (sem vals y)) : (addApp st f x y).Sound vals := by
  refine ⟨hst.1, hst.2.1, fun a b c hab => ?_⟩
  simp only [addApp, Std.HashMap.getElem?_insert] at hab
  split at hab
  · rename_i heq; simp only [beq_iff_eq, Prod.mk.injEq] at heq; simp only [Option.some.injEq] at hab
    obtain ⟨rfl, rfl⟩ := heq; subst hab; exact hfxy
  · exact hst.2.2 a b c hab

theorem checkStep_sound (vals : Array ValSpec) (hwf : valsWf vals = true) (st st' : State)
    (hst : st.Sound vals) (step : Step) (h : checkStep vals st step = some st') : st'.Sound vals := by
  cases step with
  | normBase v =>
    simp only [checkStep] at h; cases hg : vals[v]? with | none => simp [hg] at h | some vs =>
      cases vs with
      | num => simp only [hg, Option.some.injEq] at h; subst h; exact setNorm_sound hst (by rw [sem_num vals hg]; exact cls_norm_N)
      | sink => simp only [hg, Option.some.injEq] at h; subst h; exact setNorm_sound hst (by rw [sem_sink vals hg]; exact cls_norm_S)
      | any => simp only [hg, Option.some.injEq] at h; subst h; exact setNorm_sound hst (by rw [sem_any vals hg]; exact cls_norm_Any)
      | arr d c =>
        simp only [hg, Option.some.injEq] at h; subst h
        have hw := wf_of_get vals hwf hg; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
        exact setNorm_sound hst (by rw [sem_arr vals hg hw.1]; exact cls_norm_Arr _ _)
      | _ => simp [hg] at h
  | normConst v b =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hc.1; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      exact setNorm_sound hst (by rw [sem_const vals hc.1 hw]; exact cls_norm_Const (hst.1 b hc.2))
    · cases h
  | normLam v s y =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨hL, hs⟩, happ⟩, hny⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hApp := hst.2.2 v s y happ; rw [sem_sink vals hs] at hApp
      exact setNorm_sound hst (cls_norm_lam_var0 (isLam_of_spec vals hwf hL) hApp (hst.1 y hny))
    · cases h
  | normInterL v a =>
    simp only [checkStep] at h; cases hg : vals[v]? with | none => simp [hg] at h | some vs =>
      cases vs with
      | inter a' b' =>
        simp only [hg] at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hna⟩
          simp only [Option.some.injEq] at h; subst h
          have hw := wf_of_get vals hwf hg; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact setNorm_sound hst (by rw [sem_inter vals hg hw]; exact norm_inter_l (hst.1 a hna))
        · cases h
      | _ => simp [hg] at h
  | normUnion v a b =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨hv, hna⟩, hnb⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hv; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact setNorm_sound hst (by rw [sem_union vals hv hw]; exact norm_union (hst.1 a hna) (hst.1 b hnb))
    · cases h
  | subRefl v => simp only [checkStep, Option.some.injEq] at h; subst h; exact addSub_sound hst (fun _ ht => ht)
  | subTrans u v w =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq] at h; subst h
      exact addSub_sound hst (fun t ht => hst.2.1 v w hc.2 t (hst.2.1 u v hc.1 t ht))
    · cases h
  | subToAny v a =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      exact addSub_sound hst (by rw [sem_any vals hc.1]; exact hst.1 v hc.2)
    · cases h
  | subToTop v t =>
    simp only [checkStep] at h; split at h
    · rename_i ht; simp only [beq_iff_eq] at ht; simp only [Option.some.injEq] at h; subst h
      exact addSub_sound hst (by rw [sem_top vals ht]; exact sub_to_top _)
    · cases h
  | subSinkArr s arrId d s' =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨hs, ha⟩, hs'⟩, hnd⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf ha; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      refine addSub_sound hst ?_; rw [sem_sink vals hs, sem_arr vals ha hw.1, sem_sink vals hs']
      exact sink_sub_arr (hst.1 d hnd)
    · cases h
  | subArrCongr u v d1 c1 d2 c2 =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨hu, hv⟩, hd⟩, hcc⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hwu := wf_of_get vals hwf hu; have hwv := wf_of_get vals hwf hv
      simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hwu hwv
      refine addSub_sound hst ?_; rw [sem_arr vals hu hwu.1, sem_arr vals hv hwv.1]
      exact arr_sub_congr (hst.2.1 d2 d1 hd) (hst.2.1 c1 c2 hcc)
    · cases h
  | subLamIter u v =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hc.2; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      refine addSub_sound hst ?_; rw [sem_iter vals hc.2 hw]; exact cls_lam_sub_P (isLam_of_spec vals hwf hc.1)
    · cases h
  | subSinkCollapse v a s =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨hL, ha⟩, hs⟩, happ⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hApp := hst.2.2 v a s happ; rw [sem_any vals ha, sem_sink vals hs] at hApp
      refine addSub_sound hst ?_; rw [sem_sink vals hs]; exact sink_collapse (isLam_of_spec vals hwf hL) hApp
    · cases h
  | subArrIntro v arrId d c r s =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨hL, ha⟩, hv0⟩, hnc⟩, happ⟩, hsub⟩ := hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf ha; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      refine addSub_sound hst ?_; rw [sem_arr vals ha hw.1]
      exact arr_intro (isLam_of_spec vals hwf hL) (hasVar0Val_sound vals st hst hv0)
        (hst.1 c hnc) (fun f x hf hx => hst.2.1 r c hsub _ (hst.2.2 v d r happ f x hf hx))
    · cases h
  | subInterL u a b =>
    simp only [checkStep] at h; split at h
    · rename_i hu; simp only [beq_iff_eq] at hu; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_inter vals hu hw]; exact sub_inter_l _ _)
    · cases h
  | subInterR u a b =>
    simp only [checkStep] at h; split at h
    · rename_i hu; simp only [beq_iff_eq] at hu; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_inter vals hu hw]; exact sub_inter_r _ _)
    · cases h
  | subInterIntro u v a b =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨hv, hua⟩, hub⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hv; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_inter vals hv hw]; exact sub_inter_intro (hst.2.1 u a hua) (hst.2.1 u b hub))
    · cases h
  | subUnionL u a b =>
    simp only [checkStep] at h; split at h
    · rename_i hu; simp only [beq_iff_eq] at hu; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_union vals hu hw]; exact sub_union_l _ _)
    · cases h
  | subUnionR u a b =>
    simp only [checkStep] at h; split at h
    · rename_i hu; simp only [beq_iff_eq] at hu; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_union vals hu hw]; exact sub_union_r _ _)
    · cases h
  | subUnionElim u c a b =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨hu, hac⟩, hbc⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact addSub_sound hst (by rw [sem_union vals hu hw]; exact sub_union_elim (hst.2.1 a c hac) (hst.2.1 b c hbc))
    · cases h
  | appSink s x =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      refine addApp_sound hst ?_; rw [sem_sink vals hc.1]; exact cls_S_app (hst.1 x hc.2)
    · cases h
  | appNumNum n =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      refine addApp_sound hst ?_; rw [sem_num vals hc]; exact cls_NN
    · cases h
  | appNumIter n x p =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hc.2; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      refine addApp_sound hst ?_; rw [sem_num vals hc.1, sem_iter vals hc.2 hw]; exact cls_NA _
    · cases h
  | appNumIterSelf n p =>
    simp only [checkStep] at h; cases hp : vals[p]? with | none => simp [hp] at h | some vp =>
      cases vp with
      | iter _ =>
        simp only [hp] at h; split at h
        · rename_i hn; simp only [beq_iff_eq] at hn; simp only [Option.some.injEq] at h; subst h
          have hw := wf_of_get vals hwf hp; simp only [ValSpec.wf, decide_eq_true_eq] at hw
          refine addApp_sound hst ?_; rw [sem_num vals hn, sem_iter vals hp hw]; exact cls_NP _
        · cases h
      | _ => simp [hp] at h
  | appConst f b x =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hc; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      have hcl := (sem_closed_renInv vals hwf b (Nat.lt_trans hw (lt_of_getElem?_some hc))).1
      refine addApp_sound hst ?_; rw [sem_const vals hc hw]; exact cls_Const _ hcl
    · cases h
  | appArr f d c x =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hc.1; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      refine addApp_sound hst ?_; rw [sem_arr vals hc.1 hw.1]
      exact fun ft xt hft hxt => hft.2 xt (hst.2.1 x d hc.2 xt hxt)
    · cases h
  | appSub f x f' x' y' y =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨hf, hx⟩, happ⟩, hy⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      exact addApp_sound hst fun ft xt hft hxt =>
        hst.2.1 y' y hy _ (hst.2.2 f' x' y' happ _ _ (hst.2.1 f f' hf _ hft) (hst.2.1 x x' hx _ hxt))
    · cases h
  | appIter p g x y z gz =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨hp, hzlt⟩, hgx⟩, hyz⟩, hgz⟩, hgzz⟩ := hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hp; simp only [ValSpec.wf, decide_eq_true_eq] at hw
      refine addApp_sound hst ?_; rw [sem_iter vals hp hw]
      exact cls_P_widen (sem_closed_renInv vals hwf z hzlt).1 (hst.2.2 g x y hgx) (hst.2.1 y z hyz)
        (fun ft xt hft hxt => hst.2.1 gz z hgzz _ (hst.2.2 g z gz hgz ft xt hft hxt))
    · cases h
  | appLam f x y wit =>
    simp only [checkStep] at h; cases hf : vals[f]? with | none => simp [hf] at h | some vf =>
      cases vf with
      | lam body env =>
        simp only [hf] at h; split at h
        · rename_i hev; simp only [beq_iff_eq] at hev; simp only [Option.some.injEq] at h; subst h
          have hclosed : ClosedCls (sem vals y) := by
            by_cases hy : y < vals.size
            · exact (sem_closed_renInv vals hwf y hy).1
            · intro _ _ _ ht; rw [sem, Array.getElem?_eq_none (by omega : vals.size ≤ y)] at ht; cases ht
          refine addApp_sound hst ?_; rw [sem_lam_eq vals hwf hf]
          rintro ft xt ⟨σ, hσ, hfc⟩ hxt
          have heval := checkEval_sound vals hwf st hst (x :: env) body wit y hev (consSub xt σ) (fun i v hi => by
            cases i with
            | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hxt
            | succ j =>
              simp only [List.getElem?_cons_succ] at hi
              exact hσ j (sem vals v) (by rw [List.getElem?_map, hi]; rfl))
          have hbeta : BetaConv (app ft xt) (psub (consSub xt σ) body) :=
            (hfc.app_congr (.refl xt)).trans (by rw [← subst_psub_shift]; exact .of_steps (.next .root .refl))
          exact hclosed _ _ hbeta.symm heval
        · cases h
      | _ => simp [hf] at h
  | appUnionL u x y a b ya yb =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨hu, hax⟩, hya⟩, hbx⟩, hyb⟩ := hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      refine addApp_sound hst ?_; rw [sem_union vals hu hw]
      exact app_union_l (fun ft xt hft hxt => hst.2.1 ya y hya _ (hst.2.2 a x ya hax ft xt hft hxt))
        (fun ft xt hft hxt => hst.2.1 yb y hyb _ (hst.2.2 b x yb hbx ft xt hft hxt))
    · cases h
  | appUnionR f u y a b ya yb =>
    simp only [checkStep] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨hu, hfa⟩, hya⟩, hfb⟩, hyb⟩ := hc; simp only [Option.some.injEq] at h; subst h
      have hw := wf_of_get vals hwf hu; simp only [ValSpec.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
      refine addApp_sound hst ?_; rw [sem_union vals hu hw]
      exact app_union_r (fun ft xt hft hxt => hst.2.1 ya y hya _ (hst.2.2 f a ya hfa ft xt hft hxt))
        (fun ft xt hft hxt => hst.2.1 yb y hyb _ (hst.2.2 f b yb hfb ft xt hft hxt))
    · cases h

def checkSteps (vals : Array ValSpec) : State → List Step → Option State
  | st, [] => some st
  | st, s :: rest => match checkStep vals st s with | some st' => checkSteps vals st' rest | none => none

theorem checkSteps_sound (vals : Array ValSpec) (hwf : valsWf vals = true)
    (st st' : State) (steps : List Step) (hst : st.Sound vals)
    (h : checkSteps vals st steps = some st') : st'.Sound vals := by
  induction steps generalizing st with
  | nil => simp only [checkSteps, Option.some.injEq] at h; subst h; exact hst
  | cons s rest ih =>
    unfold checkSteps at h
    cases hs : checkStep vals st s with
    | none => simp [hs] at h
    | some st1 => simp only [hs] at h; exact ih st1 (checkStep_sound vals hwf st st1 hst s hs) h

structure Cert where
  vals : Array ValSpec
  steps : List Step
  rootWit : EvalWit
  rootVal : Nat

def verifyEndoCert (t : Term) (c : Cert) : Bool :=
  if !valsWf c.vals then false
  else match checkSteps c.vals { norm := {}, sub := {}, app := {} } c.steps with
    | none => false
    | some st =>
      match checkEval c.vals st [] t c.rootWit with
      | some y => y == c.rootVal && st.norm.contains y
      | none => false

theorem verifyEndoCert_sound {t : Term} {c : Cert} (h : verifyEndoCert t c = true) : HasNormalForm t := by
  unfold verifyEndoCert at h; split at h; cases h
  rename_i hwf_neg; have hwf : valsWf c.vals = true := by simpa using hwf_neg
  have hinit : State.Sound c.vals { norm := {}, sub := {}, app := {} } :=
    ⟨fun _ hv => by simp at hv, fun _ _ huv => by simp at huv, fun _ _ _ hf => by simp at hf⟩
  cases hcs : checkSteps c.vals { norm := {}, sub := {}, app := {} } c.steps with
  | none => simp [hcs] at h
  | some st =>
    simp only [hcs] at h; have hst := checkSteps_sound c.vals hwf _ st c.steps hinit hcs
    cases hev : checkEval c.vals st [] t c.rootWit with
    | none => simp [hev] at h
    | some y =>
      simp only [hev, Bool.and_eq_true, beq_iff_eq] at h
      have hsem := checkEval_sound c.vals hwf st hst [] t c.rootWit y hev var (fun _ _ hi => by cases hi)
      rw [psub_var] at hsem; exact hst.1 y h.2 t hsem

-- ============================================================================
-- 4. ASCII Wire Parser (`BEndo`) & Top-Level Verifiers (`verifyBlcEndo`)
-- ============================================================================

def parseOpenBlcAux : Nat → List Char → Option (Term × List Char)
  | 0, _ => none
  | fuel + 1, '0' :: '0' :: cs => do let (b, r) ← parseOpenBlcAux fuel cs; return (lam b, r)
  | fuel + 1, '0' :: '1' :: cs => do
    let (f, m) ← parseOpenBlcAux fuel cs; let (a, r) ← parseOpenBlcAux fuel m; return (app f a, r)
  | _ + 1, '1' :: cs => do let (idx, r) ← DecoratedChurch.countOnes cs 0; return (var idx, r)
  | _, _ => none

def parseOpenBlc (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, r) ← parseOpenBlcAux (cs.length + 1) cs
  guard r.isEmpty; return t

def parseNats : Nat → List String → Option (List Nat × List String)
  | 0, rest => some ([], rest)
  | k + 1, s :: rest => do
    let n ← s.toNat?; let (ns, r) ← parseNats k rest; return (n :: ns, r)
  | _, [] => none

def parseValSpec : List String → Option (ValSpec × List String)
  | "N" :: r => some (.num, r)
  | "S" :: r => some (.sink, r)
  | "A" :: r => some (.any, r)
  | "T" :: r => some (.top, r)
  | "R" :: ds :: cs :: r => do return (.arr (← ds.toNat?) (← cs.toNat?), r)
  | "&" :: a :: b :: r => do return (.inter (← a.toNat?) (← b.toNat?), r)
  | "|" :: a :: b :: r => do return (.union (← a.toNat?) (← b.toNat?), r)
  | "C" :: bs :: r => do return (.const (← bs.toNat?), r)
  | "L" :: bodyBits :: ks :: r => do
    let b ← parseOpenBlc bodyBits; let k ← ks.toNat?
    let (env, r2) ← parseNats k r; return (.lam b env, r2)
  | "I" :: gs :: r => do return (.iter (← gs.toNat?), r)
  | _ => none

def parseValSpecs : Nat → List String → Array ValSpec → Option (Array ValSpec × List String)
  | 0, r, acc => some (acc, r)
  | k + 1, r, acc => do let (v, r1) ← parseValSpec r; parseValSpecs k r1 (acc.push v)

mutual
def parseEvalWit : Nat → List String → Option (EvalWit × List String)
  | 0, _ => none
  | _ + 1, "v" :: is :: r => do return (.wVar (← is.toNat?), r)
  | _ + 1, "n" :: id :: r => do return (.wNum (← id.toNat?), r)
  | _ + 1, "t" :: id :: r => do return (.wTop (← id.toNat?), r)
  | fuel + 1, "c" :: id :: r => do
    let (bw, r1) ← parseEvalWit fuel r; return (.wConst (← id.toNat?) bw, r1)
  | _ + 1, "l" :: id :: r => do return (.wLam (← id.toNat?), r)
  | fuel + 1, "e" :: id :: ks :: r => do
    let (ws, r1) ← parseEvalWits fuel (← ks.toNat?) r; return (.wEarly (← id.toNat?) ws, r1)
  | fuel + 1, "a" :: res :: r => do
    let (fw, r1) ← parseEvalWit fuel r; let (aw, r2) ← parseEvalWit fuel r1
    return (.wApp fw aw (← res.toNat?), r2)
  | fuel + 1, "s" :: toId :: r => do
    let (inner, r1) ← parseEvalWit fuel r; return (.wSub inner (← toId.toNat?), r1)
  | _, _ => none

def parseEvalWits : Nat → Nat → List String → Option (List EvalWit × List String)
  | _, 0, r => some ([], r)
  | 0, _ + 1, _ => none
  | fuel + 1, k + 1, r => do
    let (w, r1) ← parseEvalWit fuel r; let (ws, r2) ← parseEvalWits fuel k r1; return (w :: ws, r2)
end

def parseStep (fuel : Nat) : List String → Option (Step × List String)
  | "nb" :: a :: r => do return (.normBase (← a.toNat?), r)
  | "nc" :: a :: b :: r => do return (.normConst (← a.toNat?) (← b.toNat?), r)
  | "nl" :: a :: b :: c :: r => do return (.normLam (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ni" :: a :: b :: r => do return (.normInterL (← a.toNat?) (← b.toNat?), r)
  | "nu" :: a :: b :: c :: r => do return (.normUnion (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "sr" :: a :: r => do return (.subRefl (← a.toNat?), r)
  | "st" :: a :: b :: c :: r => do return (.subTrans (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "sa" :: a :: b :: r => do return (.subToAny (← a.toNat?) (← b.toNat?), r)
  | "sp" :: a :: b :: r => do return (.subToTop (← a.toNat?) (← b.toNat?), r)
  | "ss" :: a :: b :: c :: d :: r => do return (.subSinkArr (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?), r)
  | "sg" :: a :: b :: c :: d :: e :: f :: r => do
    return (.subArrCongr (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?) (← e.toNat?) (← f.toNat?), r)
  | "si" :: a :: b :: r => do return (.subLamIter (← a.toNat?) (← b.toNat?), r)
  | "sc" :: a :: b :: c :: r => do return (.subSinkCollapse (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "sn" :: a :: b :: c :: d :: e :: f :: r => do
    return (.subArrIntro (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?) (← e.toNat?) (← f.toNat?), r)
  | "il" :: a :: b :: c :: r => do return (.subInterL (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ir" :: a :: b :: c :: r => do return (.subInterR (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ii" :: a :: b :: c :: d :: r => do return (.subInterIntro (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?), r)
  | "ul" :: a :: b :: c :: r => do return (.subUnionL (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ur" :: a :: b :: c :: r => do return (.subUnionR (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ue" :: a :: b :: c :: d :: r => do return (.subUnionElim (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?), r)
  | "as" :: a :: b :: r => do return (.appSink (← a.toNat?) (← b.toNat?), r)
  | "an" :: a :: r => do return (.appNumNum (← a.toNat?), r)
  | "ai" :: a :: b :: c :: r => do return (.appNumIter (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ap" :: a :: b :: r => do return (.appNumIterSelf (← a.toNat?) (← b.toNat?), r)
  | "ac" :: a :: b :: c :: r => do return (.appConst (← a.toNat?) (← b.toNat?) (← c.toNat?), r)
  | "ar" :: a :: b :: c :: d :: r => do return (.appArr (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?), r)
  | "au" :: a :: b :: c :: d :: e :: f :: r => do
    return (.appSub (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?) (← e.toNat?) (← f.toNat?), r)
  | "at" :: a :: b :: c :: d :: e :: f :: r => do
    return (.appIter (← a.toNat?) (← b.toNat?) (← c.toNat?) (← d.toNat?) (← e.toNat?) (← f.toNat?), r)
  | "al" :: a :: b :: c :: r => do
    let (w, r1) ← parseEvalWit fuel r; return (.appLam (← a.toNat?) (← b.toNat?) (← c.toNat?) w, r1)
  | "aul" :: u :: x :: y :: a :: b :: ya :: yb :: r => do
    return (.appUnionL (← u.toNat?) (← x.toNat?) (← y.toNat?) (← a.toNat?) (← b.toNat?) (← ya.toNat?) (← yb.toNat?), r)
  | "aur" :: f :: u :: y :: a :: b :: ya :: yb :: r => do
    return (.appUnionR (← f.toNat?) (← u.toNat?) (← y.toNat?) (← a.toNat?) (← b.toNat?) (← ya.toNat?) (← yb.toNat?), r)
  | _ => none

def parseSteps (fuel : Nat) : Nat → List String → List Step → Option (List Step × List String)
  | 0, r, acc => some (acc.reverse, r)
  | k + 1, r, acc => do let (s, r1) ← parseStep fuel r; parseSteps fuel k r1 (s :: acc)

def parseEndoCert (tokens : List String) : Option Cert := do
  let fuel := tokens.length + 1
  match tokens with
  | nv :: r0 =>
    let (vals, r1) ← parseValSpecs (← nv.toNat?) r0 #[]
    match r1 with
    | ns :: r2 =>
      let (steps, r3) ← parseSteps fuel (← ns.toNat?) r2 []
      match r3 with
      | rv :: r4 =>
        let (rwit, r5) ← parseEvalWit fuel r4
        guard r5.isEmpty
        return { vals, steps, rootWit := rwit, rootVal := ← rv.toNat? }
      | _ => none
    | _ => none
  | _ => none

def parseEndoPayload : List String → Option (Nat × Cert)
  | "D" :: dk :: rest => do return (← dk.toNat?, ← parseEndoCert rest)
  | rest => do return (0, ← parseEndoCert rest)

/-- Verify a `BEndo` certificate from BLC bitstring and tokenized payload. -/
def verifyBlcEndo (bits : String) (payload : List String) : Bool :=
  match DecoratedChurch.parseBlc bits, parseEndoPayload payload with
  | some t, some (k, cert) => verifyEndoCert (iterDev k t) cert
  | _, _ => false

theorem verifyBlcEndo_sound {bits : String} {payload : List String}
    (h : verifyBlcEndo bits payload = true) : ∃ t, DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcEndo at h
  cases hb : DecoratedChurch.parseBlc bits with
  | none => simp [hb] at h
  | some t =>
    cases hc : parseEndoPayload payload with
    | none => simp [hb, hc] at h
    | some p =>
      rcases p with ⟨k, cert⟩; simp only [hb, hc] at h
      obtain ⟨nf, st, hnf⟩ := verifyEndoCert_sound h
      exact ⟨t, rfl, nf, (iterDevSteps k t).trans st, hnf⟩

def splitBlcEndoArgs : List String → Option (String × List String)
  | "BEndo" :: bits :: rest => some (bits, rest)
  | bits :: rest => some (bits, rest)
  | _ => none

def verifyBlcEndoLine (args : List String) : Bool :=
  match splitBlcEndoArgs args with
  | some (bits, payload) => verifyBlcEndo bits payload
  | none => false

theorem verifyBlcEndoLine_sound {args : List String} (h : verifyBlcEndoLine args = true) :
    ∃ bits payload t, splitBlcEndoArgs args = some (bits, payload) ∧
      DecoratedChurch.parseBlc bits = some t ∧ HasNormalForm t := by
  unfold verifyBlcEndoLine at h
  cases hs : splitBlcEndoArgs args with
  | none => simp [hs] at h
  | some p =>
    rcases p with ⟨bits, payload⟩; simp only [hs] at h
    obtain ⟨t, ht, hnf⟩ := verifyBlcEndo_sound h
    exact ⟨bits, payload, t, rfl, ht, hnf⟩

def verifyBlcEndoStr (line : String) : Bool :=
  verifyBlcEndoLine (line.splitOn " " |>.filter (!·.isEmpty))

-- ============================================================================
-- 5. Live Kernel `#guard` Checks (Sink-Collapse, 45b H H K, Early, Omega, S∘E)
-- ============================================================================

-- 1. Sink-Collapse + E/F/E2 on `λs. (λa. s a) (λb. s b)` (`0001000111010000111010`)
#guard verifyBlcEndoStr
  "BEndo 0001000111010000111010 8 N S A R 1 1 R 3 1 R 3 3 L 0111010 1 1 L 01000111010000111010 0 15 nb 1 nb 2 nb 3 nb 4 nb 5 ss 1 3 1 1 ss 1 4 3 1 sr 3 sg 4 5 3 1 3 3 as 1 2 al 6 2 1 a 1 v 1 v 0 sc 6 2 1 as 1 1 al 7 1 1 a 1 s 1 l 6 s 1 l 6 nl 7 1 1 7 l 7" = true

-- 2. 45-bit `H H K` (`010001011010000011000010110000001110011101010`)
#guard verifyBlcEndoStr
  "BEndo 010001011010000011000010110000001110011101010 7 N S L 010110000001110011101010 0 I 2 L 00110 0 C 0 L 010110100000110 0 11 nb 0 sr 0 an 0 ai 0 2 3 al 2 0 0 a 0 a 0 v 0 n 0 v 0 al 4 0 5 c 5 v 0 ac 5 0 4 al 2 4 0 a 0 a 5 v 0 n 0 v 0 at 3 2 4 0 0 0 al 2 2 3 a 3 a 0 v 0 n 0 v 0 al 6 2 0 a 0 a 3 v 0 v 0 l 4 0 a 0 l 6 l 2" = true

-- 3. `wEarly` positive guard: `λs. (λx. (s s) x)` (`0000010111011010`) capturing `s s : S` early!
#guard verifyBlcEndoStr
  "BEndo 0000010111011010 4 N S L 0111010 1 1 L 00010111011010 0 5 nb 1 as 1 1 al 2 1 1 a 1 v 1 v 0 al 3 1 2 e 2 1 a 1 v 0 v 0 nl 2 1 1 3 l 3" = false
-- Wait: rootVal 3 needs `nl 3 1 2` to be proved normal!
#guard verifyBlcEndoStr
  "BEndo 0000010111011010 4 N S L 0111010 1 1 L 00010111011010 0 6 nb 1 as 1 1 al 2 1 1 a 1 v 1 v 0 al 3 1 2 e 2 1 a 1 v 0 v 0 nl 2 1 1 nl 3 1 2 3 l 3" = true

-- 4. Negative `#guard` on Omega (`010001101000011010`)
#guard verifyBlcEndoStr
  "BEndo 010001101000011010 2 N S 1 nb 1 1 l 1" = false

-- 5. Negative `#guard` on `S ∘ E` counterexample: `λy. y (λz. y z)` (`000110000111010`)
-- Attempting Sink-Collapse fails because `y` is in function position against `A` (no `app (A, _)` exists)!
#guard verifyBlcEndoStr
  "BEndo 000110000111010 5 N S A L 0111010 1 2 L 0110000111010 0 5 nb 1 nb 2 al 4 2 1 a 1 v 0 l 3 sc 4 2 1 nl 4 1 1 4 l 4" = false
#guard verifyBlcEndoStr
  "BEndo 01000110000111010000110000111010 4 N S A L 0110000111010 0 4 nb 1 nb 2 sc 3 2 1 as 1 1 1 a 1 s 1 l 3 s 1 l 3" = false
-- 6. v3 Positive `#guard`s: LID 451099473 (`wTop`+`Const`), open46#2, `ClsInter` (`&`), `S^(2)`
#guard verifyBlcEndoStr
  "BEndo 01000101011010101000000111001110010111000110110 20 S A T L 01010110101010 0 L 000111001110010111000110110 0 L 0111001111001011111000110111110 4 4 4 4 4 C 1 C 4 L 0111001111001011111000110111110 4 7 7 7 7 L 0111001111001011111000110111110 4 5 5 5 5 C 5 C 7 L 0111001111001011111000110111110 4 11 11 11 11 L 0111001111001011111000110111110 4 8 8 8 8 C 9 L 0111001111001011111000110111110 4 14 14 14 14 L 0111001111001011111000110111110 4 9 9 9 9 L 0111001111001011111000110111110 4 16 16 16 16 C 0 L 0111001111001011111000110111110 4 0 0 0 0 45 al 4 16 17 e 17 4 v 0 v 0 v 0 v 0 al 4 9 16 e 16 4 v 0 v 0 v 0 v 0 ac 14 9 2 al 15 4 9 a 9 v 1 t 2 al 4 14 15 e 15 4 v 0 v 0 v 0 v 0 al 5 9 17 a 17 v 1 a 16 v 2 a 9 a 15 v 3 c 14 v 0 v 4 al 4 5 9 e 9 4 v 0 v 0 v 0 v 0 al 4 4 5 e 5 4 v 0 v 0 v 0 v 0 ac 7 4 2 al 8 4 4 a 4 v 1 t 2 al 4 7 8 e 8 4 v 0 v 0 v 0 v 0 al 5 4 9 a 9 v 1 a 5 v 2 a 4 a 8 v 3 c 7 v 0 v 4 al 8 13 4 a 4 v 1 t 2 al 4 8 13 e 13 4 v 0 v 0 v 0 v 0 al 8 10 4 a 4 v 1 t 2 al 13 5 4 a 4 v 1 a 4 v 2 a 13 a 4 v 3 c 10 v 0 v 4 ac 11 7 2 al 12 4 7 a 7 v 1 t 2 al 4 11 12 e 12 4 v 0 v 0 v 0 v 0 al 5 7 13 a 13 v 1 a 8 v 2 a 7 a 12 v 3 c 11 v 0 v 4 al 9 4 17 a 17 v 1 a 9 v 2 a 4 a 13 v 3 c 7 v 0 v 4 al 3 4 17 a 17 a 9 a 5 v 0 v 0 v 0 v 0 nb 0 as 0 0 nb 1 nc 6 1 as 0 6 al 19 1 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 c 6 v 0 v 4 sc 19 1 0 al 4 0 0 s 0 e 19 4 v 0 v 0 v 0 v 0 nl 4 0 0 as 0 4 ac 18 0 1 sc 18 1 0 al 5 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 18 v 0 v 4 nl 5 0 0 as 0 5 al 9 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 18 v 0 v 4 nl 9 0 0 as 0 9 al 16 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 18 v 0 v 4 nl 16 0 0 as 0 16 al 17 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 18 v 0 v 4 nl 17 0 0 17 a 17 e 3 0 e 4 0" = true
#guard verifyBlcEndoStr
  "BEndo 0100010101101010100000011100111001011100011010 19 S A T L 01010110101010 0 L 00011100111001011100011010 0 L 011100111100101111100011010 3 4 4 4 C 1 C 4 L 011100111100101111100011010 3 7 7 7 L 011100111100101111100011010 3 5 5 5 C 7 L 011100111100101111100011010 3 10 10 10 L 011100111100101111100011010 3 8 8 8 C 9 L 011100111100101111100011010 3 13 13 13 L 011100111100101111100011010 3 9 9 9 L 011100111100101111100011010 3 15 15 15 C 0 L 011100111100101111100011010 3 0 0 0 38 al 4 15 16 e 16 3 v 0 v 0 v 0 al 4 9 15 e 15 3 v 0 v 0 v 0 ac 13 9 2 al 14 9 9 a 9 v 1 t 2 al 4 13 14 e 14 3 v 0 v 0 v 0 al 5 9 16 a 16 v 1 a 15 v 2 a 9 a 14 v 3 c 13 v 0 v 0 al 4 5 9 e 9 3 v 0 v 0 v 0 al 4 4 5 e 5 3 v 0 v 0 v 0 ac 7 4 2 al 8 4 4 a 4 v 1 t 2 al 4 7 8 e 8 3 v 0 v 0 v 0 al 5 4 9 a 9 v 1 a 5 v 2 a 4 a 8 v 3 c 7 v 0 v 0 al 8 5 4 a 4 v 1 t 2 al 8 7 4 a 4 v 1 t 2 al 12 4 4 a 4 v 1 a 4 v 2 a 5 a 4 v 3 c 7 v 0 v 0 al 4 8 12 e 12 3 v 0 v 0 v 0 ac 10 7 2 al 11 7 7 a 7 v 1 t 2 al 4 10 11 e 11 3 v 0 v 0 v 0 al 5 7 12 a 12 v 1 a 8 v 2 a 7 a 11 v 3 c 10 v 0 v 0 al 9 4 16 a 16 v 1 a 9 v 2 a 4 a 12 v 3 c 7 v 0 v 0 al 3 4 16 a 16 a 9 a 5 v 0 v 0 v 0 v 0 nb 0 as 0 0 nb 1 as 0 1 nc 6 1 as 0 6 al 18 1 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 c 6 v 0 v 0 sc 18 1 0 al 4 0 0 s 0 e 18 3 v 0 v 0 v 0 ac 17 0 1 sc 17 1 0 al 5 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 17 v 0 v 0 al 9 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 17 v 0 v 0 al 15 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 17 v 0 v 0 al 16 0 0 a 0 v 1 a 0 v 2 a 0 a 0 v 3 s 0 c 17 v 0 v 0 nl 16 0 0 16 a 16 e 3 0 e 4 0" = true
#guard verifyBlcEndoStr
  "BEndo 0010 5 S R 0 0 R 1 1 & 1 2 L 10 0 11 nb 0 nb 1 ss 0 1 0 0 al 4 0 0 v 0 sr 0 sn 4 1 0 0 0 0 al 4 1 1 v 0 sr 1 sn 4 2 1 1 1 0 ii 4 3 1 2 ni 3 1 3 s 3 l 4" = true
#guard verifyBlcEndoStr
  "BEndo 00000111010 5 S R 0 0 R 0 1 L 000111010 0 L 0111010 1 0 9 nb 0 nb 1 nb 2 as 0 0 al 4 0 0 a 0 v 1 v 0 sr 0 sn 4 1 0 0 0 0 al 3 0 4 l 4 sn 3 2 0 1 4 0 2 s 2 l 3" = true
-- 7. v3 Negative `#guard`s: `ClsTop` is NOT `ClsNorm` (Omega), and `W_22` rejected
#guard verifyBlcEndoStr "BEndo 010001101000011010 1 T 1 nb 0 0 t 0" = false
#guard verifyBlcEndoStr
  "BEndo 0001010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010010100000001111001110100000000111100111100001111100111100111010010100000001111001110100000000111100111100001111100111100111010010000000111100111010100000000111100111010 2 S T 2 nb 0 sp 0 1 1 t 1" = false
-- 8. v4 `#guard`s: `ClsUnion` + `IterCycle` (3703063497 & 3703063689) + `D 1` `iterDev`
#guard verifyBlcEndoStr
  "BEndo 0100010101101010100001100001100000011100111010 8 N S L 01010110101010 0 L 01100001100000011100111010 0 L 01100000011100111010 0 I 3 I 4 | 0 6 25 an 0 al 4 0 0 a 0 v 0 n 0 al 4 4 0 a 0 v 0 n 0 al 3 4 0 a 0 v 0 l 4 al 3 3 0 a 0 v 0 l 4 ul 7 0 6 ai 0 4 6 al 3 0 6 a 6 v 0 l 4 ur 7 0 6 sr 0 at 6 4 4 0 0 0 al 3 6 0 a 0 v 0 l 4 aur 3 7 7 0 6 6 0 sr 7 at 5 3 3 0 7 7 ai 0 3 5 al 2 3 7 a 7 a 5 a 0 v 0 v 0 v 0 v 0 nb 0 as 1 0 al 4 1 1 a 1 v 0 n 0 sr 1 at 6 4 1 1 1 1 nb 1 nl 6 1 1 nu 7 0 6 7 a 7 l 2 l 3" = true
#guard verifyBlcEndoStr
  "BEndo 0100011001011010100001100001100000011100111010 8 N S L 01100101101010 0 L 01100001100000011100111010 0 L 01100000011100111010 0 I 3 I 4 | 0 6 26 an 0 al 4 0 0 a 0 v 0 n 0 al 4 4 0 a 0 v 0 n 0 al 3 4 0 a 0 v 0 l 4 ul 7 0 6 ai 0 4 6 al 3 0 6 a 6 v 0 l 4 ur 7 0 6 sr 0 at 6 4 4 0 0 0 al 3 6 0 a 0 v 0 l 4 aur 3 7 7 0 6 6 0 sr 7 at 5 3 4 0 7 7 al 3 5 7 a 7 v 0 l 4 ai 0 3 5 al 3 3 0 a 0 v 0 l 4 al 2 3 7 a 7 v 0 a 5 a 0 v 0 v 0 v 0 nb 0 as 1 0 al 4 1 1 a 1 v 0 n 0 sr 1 at 6 4 1 1 1 1 nb 1 nl 6 1 1 nu 7 0 6 7 a 7 l 2 l 3" = true
#guard verifyBlcEndoStr "BEndo 0100100010 D 1 2 S L 10 0 3 nb 0 al 1 0 0 v 0 nl 1 0 0 1 l 1" = true

end Limb.Theory.EndoClasses
