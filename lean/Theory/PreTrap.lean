import Trap
import OmegaCore
import Verify
import Theory.LambdaI
import Theory.DecoratedChurch

/-!
`PreTrap.lean` — Full-β Finite Semantic Preorder Trap Algebra (Limb v1.2.0-rc3, wire tag `BPT`).
Unified pure-`λI` (`erasing = false`) and erasing (`erasing = true`) preorder trap semantics.
Wire format (`BW`/`BLI L` wrappable via `verifyPreTrapTerm`):
`BPT <bits> <k> <paths|-> <m> <edges|-> <flat_table_digits>` (`k ≤ 64`, `1 ≤ m ≤ 9`, `a:b` edges).
Zero `sorry`/`axiom`/`partial`/`native_decide`; standard Lean axioms only.
-/
namespace Limb.Theory.PreTrap
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.OmegaVerify Limb.Theory.LambdaI
open Limb.Theory.DecoratedChurch

abbrev Elem (m : Nat) := Fin (m + 1)
def botElem (m : Nat) : Elem m := ⟨0, Nat.zero_lt_succ m⟩
def topElem (m : Nat) : Elem m := ⟨m, Nat.lt_succ_self m⟩
def pushEnv {m : Nat} (Γ : Nat → Elem m) (d : Elem m) : Nat → Elem m
  | 0 => d | i + 1 => Γ i

/-- Sound semantic axioms for a finite preorder trap algebra on `Fin (m + 1)`. -/
structure ValidModel (m : Nat) (leq : Elem m → Elem m → Bool)
    (ap : Elem m → Elem m → Elem m) (erasing : Bool) : Prop where
  refl : ∀ a, leq a a = true
  trans : ∀ a b c, leq a b = true → leq b c = true → leq a c = true
  bot_le : ∀ a, leq (botElem m) a = true
  le_top : ∀ a, leq a (topElem m) = true
  strict_top : ∀ a, leq (topElem m) a = true → a = topElem m
  mono : ∀ a1 a2 b1 b2, leq a1 a2 = true → leq b1 b2 = true → leq (ap a1 b1) (ap a2 b2) = true
  zero_lt : ∀ b, b ≠ topElem m → ap (botElem m) b = botElem m
  top_left : ∀ b, ap (topElem m) b = topElem m
  top_right : erasing = false → ∀ a, ap a (topElem m) = topElem m

/-- Downward-closed relational semantics `V leq ap Γ t v`: under `Γ`, `t` attains at least `v`. -/
inductive V {m : Nat} (leq : Elem m → Elem m → Bool) (ap : Elem m → Elem m → Elem m) :
    (Nat → Elem m) → Term → Elem m → Prop where
  | ofVar : leq v (Γ i) = true → V leq ap Γ (var i) v
  | ofApp : V leq ap Γ f a → V leq ap Γ u b → leq v (ap a b) = true → V leq ap Γ (app f u) v
  | ofLam : (∀ d : Elem m, V leq ap (pushEnv Γ d) B (ap f d)) → leq v f = true → V leq ap Γ (lam B) v

section Soundness
variable {m : Nat} {leq : Elem m → Elem m → Bool} {ap : Elem m → Elem m → Elem m} {erasing : Bool}

theorem V.down (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v) (hle : leq v' v = true) :
    V leq ap Γ t v' := by
  cases h with
  | ofVar hv => exact .ofVar (M.trans _ _ _ hle hv)
  | ofApp hf hu hv => exact .ofApp hf hu (M.trans _ _ _ hle hv)
  | ofLam hb hv => exact .ofLam hb (M.trans _ _ _ hle hv)

/-- `(Lam-Mono)` / environment monotonicity. -/
theorem V.mono (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v)
    (henv : ∀ i, leq (Γ i) (Δ i) = true) : V leq ap Δ t v := by
  induction h generalizing Δ with
  | ofVar hv => exact .ofVar (M.trans _ _ _ hv (henv _))
  | ofApp _ _ hv ihf ihu => exact .ofApp (ihf henv) (ihu henv) hv
  | ofLam _ hv ih =>
    refine .ofLam (fun d => ih d (fun i => by cases i with | zero => exact M.refl d | succ i => exact henv i)) hv

/-- `(Lam-Exact-Top)`: body hitting `top` at `0` implies abstraction hits `top`. -/
theorem V.lam_exact_top (M : ValidModel m leq ap erasing)
    (h : V leq ap (pushEnv Γ (botElem m)) B (topElem m)) : V leq ap Γ (lam B) (topElem m) := by
  refine .ofLam (fun d => ?_) (M.refl _)
  rw [M.top_left d]
  exact h.mono M (fun i => by cases i with | zero => exact M.bot_le d | succ i => exact M.refl _)

theorem V.lambdaI_strict (M : ValidModel m leq ap erasing) (her : erasing = false)
    (t : Term) (ht : isLambdaI t = true) (Γ : Nat → Elem m) :
    V leq ap Γ t (botElem m) ∧
    (∀ k, 0 < Limb.Height.uses k t → Γ k = topElem m → V leq ap Γ t (topElem m)) := by
  induction t generalizing Γ with
  | var i =>
    refine ⟨.ofVar (M.bot_le _), fun k hk hΓ => ?_⟩
    simp only [Limb.Height.uses] at hk
    have hik : i = k := by split at hk <;> omega
    subst hik; exact .ofVar (by rw [hΓ]; exact M.refl _)
  | app f a ihf iha =>
    simp only [isLambdaI, Bool.and_eq_true] at ht
    obtain ⟨hf0, hft⟩ := ihf ht.1 Γ; obtain ⟨ha0, hat⟩ := iha ht.2 Γ
    refine ⟨.ofApp hf0 ha0 (M.bot_le _), fun k hk hΓ => ?_⟩
    simp only [Limb.Height.uses] at hk
    by_cases hkf : 0 < Limb.Height.uses k f
    · exact .ofApp (hft k hkf hΓ) ha0 (by rw [M.top_left]; exact M.refl _)
    · exact .ofApp hf0 (hat k (by omega) hΓ) (by rw [M.top_right her]; exact M.refl _)
  | lam b ih =>
    simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at ht
    refine ⟨.ofLam (fun d => ?_) (M.refl _), fun k hk hΓ => .ofLam (fun d => ?_) (M.refl _)⟩
    · by_cases hd : d = topElem m
      · subst hd; rw [M.top_right her]; exact (ih ht.2 (pushEnv Γ (topElem m))).2 0 ht.1 rfl
      · rw [M.zero_lt d hd]; exact (ih ht.2 (pushEnv Γ d)).1
    · rw [M.top_left]; exact (ih ht.2 (pushEnv Γ d)).2 (k + 1) hk hΓ

/-- `(Lam-Beta)` for `λI`: checking `d < m` suffices because `d = m` hits `top` automatically. -/
theorem V.lam_beta_lambdaI (M : ValidModel m leq ap erasing) (her : erasing = false)
    (hb : isLambdaI (lam B) = true)
    (h : ∀ d : Elem m, d ≠ topElem m → V leq ap (pushEnv Γ d) B (ap f d))
    (hle : leq v f = true) : V leq ap Γ (lam B) v := by
  refine .ofLam (fun d => ?_) hle
  by_cases hd : d = topElem m
  · subst hd; simp only [isLambdaI, Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [M.top_right her]; exact (V.lambdaI_strict M her B hb.2 (pushEnv Γ (topElem m))).2 0 hb.1 rfl
  · exact h d hd

theorem V.weaken (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v)
    (he : ∀ i, leq (Γ i) (Δ (bump k i)) = true) : V leq ap Δ (lift k t) v := by
  induction h generalizing Δ k with
  | ofVar hv => exact .ofVar (M.trans _ _ _ hv (he _))
  | ofApp _ _ hv ihf ihu => exact .ofApp (ihf he) (ihu he) hv
  | ofLam _ hv ih =>
    refine .ofLam (fun d => ih d (k := k + 1) (fun i => by
      cases i with
      | zero => unfold bump; rw [ite_eq_left (Nat.zero_lt_succ k)]; exact M.refl d
      | succ i => rw [bump_succ]; exact he i)) hv

theorem V.subst (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v)
    (hkeep : ∀ i, i < k → leq (Γ i) (Δ i) = true) (hhit : V leq ap Δ a (Γ k))
    (hdown : ∀ i, k < i → leq (Γ i) (Δ (i - 1)) = true) : V leq ap Δ (Limb.Trap.subst k a t) v := by
  induction h generalizing Δ k a with
  | @ofVar _ _ i hv =>
    simp only [Limb.Trap.subst]
    rcases Nat.lt_trichotomy i k with lt | eq | gt
    · rw [ite_eq_left lt]; exact .ofVar (M.trans _ _ _ hv (hkeep i lt))
    · subst eq; rw [ite_eq_right (Nat.lt_irrefl i), ite_eq_left rfl]; exact hhit.down M hv
    · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)), ite_eq_right (Ne.symm (Nat.ne_of_lt gt))]
      exact .ofVar (M.trans _ _ _ hv (hdown i gt))
  | ofApp _ _ hv ihf ihu => exact .ofApp (ihf hkeep hhit hdown) (ihu hkeep hhit hdown) hv
  | ofLam _ hv ih =>
    refine .ofLam (fun d => ih d (k := k + 1) (a := lift 0 a) ?_ ?_ ?_) hv
    · intro i hi; cases i with | zero => exact M.refl d | succ i => exact hkeep i (Nat.lt_of_succ_lt_succ hi)
    · exact hhit.weaken M (fun i => by unfold bump; rw [ite_eq_right (Nat.not_lt_zero i)]; exact M.refl _)
    · intro i hi; cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ hi)
      | succ i =>
        have hlt := Nat.lt_of_succ_lt_succ hi
        cases i with | zero => exact False.elim (Nat.not_lt_zero _ hlt) | succ j => exact hdown (j + 1) hlt

theorem V.beta (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v) (s : Beta t u) : V leq ap Γ u v := by
  induction h generalizing u with
  | ofVar _ => cases s
  | ofApp hf ha hv ihf iha =>
    cases s with
    | root =>
      cases hf with
      | ofLam hb hle =>
        have hsub := (hb _).subst M (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) ha
          (fun i hi => by cases i with | zero => contradiction | succ i => exact M.refl _)
        exact hsub.down M (M.trans _ _ _ hv (M.mono _ _ _ _ hle (M.refl _)))
    | left p => exact .ofApp (ihf p) ha hv
    | right p => exact .ofApp hf (iha p) hv
  | ofLam _ hv ih => cases s with | body p => exact .ofLam (fun d => ih d p) hv

theorem V.steps (M : ValidModel m leq ap erasing) (h : V leq ap Γ t v) (s : Steps t u) : V leq ap Γ u v := by
  induction s with | refl => exact h | next p _ ih => exact ih (h.beta M p)

theorem V.normal (M : ValidModel m leq ap erasing) (hm : 0 < m)
    (Γ : Nat → Elem m) (hΓ : ∀ i, leq (Γ i) (botElem m) = true) (t : Term) :
    (NeutralNormal t → ∀ v, V leq ap Γ t v → leq v (botElem m) = true) ∧
    (Normal t → ∀ v, V leq ap Γ t v → v ≠ topElem m) := by
  have hne : topElem m ≠ botElem m := fun h => by have := congrArg Fin.val h; simp [topElem, botElem] at this; omega
  induction t generalizing Γ with
  | var i =>
    refine ⟨fun _ v hv => by cases hv with | ofVar hle => exact M.trans _ _ _ hle (hΓ i),
      fun _ v hv htop => by subst htop; cases hv with | ofVar hle => exact hne (M.strict_top _ (M.trans _ _ _ hle (hΓ i))).symm⟩
  | lam b ih =>
    refine ⟨fun hn => False.elim (hn.not_lam b rfl), fun hnf v hv htop => ?_⟩
    subst htop; cases hv with | ofLam hbody hle =>
      have h0 := hbody (botElem m); rw [M.strict_top _ hle, M.top_left] at h0
      exact (ih (pushEnv Γ (botElem m)) (fun i => by cases i with | zero => exact M.refl _ | succ i => exact hΓ i)).2
        (fun ⟨u, p⟩ => hnf ⟨lam u, .body p⟩) (topElem m) h0 rfl
  | app f a ihf iha =>
    have hneut : NeutralNormal (app f a) → ∀ v, V leq ap Γ (app f a) v → leq v (botElem m) = true := by
      intro hn v hv; cases hn with | app hnf hna => cases hv with | ofApp hf ha hle =>
        rename_i af ba
        have hmono := M.mono af (botElem m) ba ba ((ihf Γ hΓ).1 hnf _ hf) (M.refl ba)
        rw [M.zero_lt _ ((iha Γ hΓ).2 hna _ ha)] at hmono; exact M.trans _ _ _ hle hmono
    refine ⟨hneut, fun hnf v hv htop => ?_⟩
    subst htop; rcases normal_cases hnf with hn | ⟨_, eq, _⟩
    · exact hne (M.strict_top _ (hneut hn _ hv)).symm
    · cases eq

theorem V.noNormalForm (M : ValidModel m leq ap erasing) (hm : 0 < m)
    (h : V leq ap (fun _ => botElem m) t (topElem m)) : ¬ HasNormalForm t := by
  rintro ⟨u, st, hnf⟩; exact (V.normal M hm (fun _ => botElem m) (fun _ => M.refl _) u).2 hnf _ (h.steps M st) rfl

end Soundness

/-! ### Decidable Model & Set-Evaluation Verifier -/

def checkValidModel (m : Nat) (leq : Elem m → Elem m → Bool)
    (ap : Elem m → Elem m → Elem m) (erasing : Bool) : Bool :=
  let all := List.finRange (m + 1)
  decide (0 < m) &&
  all.all (fun a => leq a a && leq (botElem m) a && leq a (topElem m) &&
    (!leq (topElem m) a || decide (a = topElem m)) &&
    (decide (a = topElem m) || decide (ap (botElem m) a = botElem m)) &&
    decide (ap (topElem m) a = topElem m) && (erasing || decide (ap a (topElem m) = topElem m))) &&
  all.all (fun a => all.all (fun b => !leq a b || all.all (fun c => !leq b c || leq a c))) &&
  all.all (fun a1 => all.all (fun a2 => !leq a1 a2 ||
    all.all (fun b1 => all.all (fun b2 => !leq b1 b2 || leq (ap a1 b1) (ap a2 b2)))))

theorem checkValidModel_sound {m : Nat} {leq : Elem m → Elem m → Bool}
    {ap : Elem m → Elem m → Elem m} {erasing : Bool} (h : checkValidModel m leq ap erasing = true) :
    0 < m ∧ ValidModel m leq ap erasing := by
  simp only [checkValidModel, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_imp_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, h1⟩, htr⟩, hmo⟩ := h
  refine ⟨hm, ⟨fun a => (h1 a).1.1.1.1.1.1, ?_, fun a => (h1 a).1.1.1.1.1.2,
    fun a => (h1 a).1.1.1.1.2, ?_, ?_, ?_, fun b => (h1 b).1.2, ?_⟩⟩
  · intro a b c hab hbc; rcases htr a b with hnb | h2
    · rw [hnb] at hab; contradiction
    · rcases h2 c with hnc | hac
      · rw [hnc] at hbc; contradiction
      · exact hac
  · intro a hta; rcases (h1 a).1.1.1.2 with hf | heq
    · rw [hf] at hta; contradiction
    · exact heq
  · intro a1 a2 b1 b2 ha hb; rcases hmo a1 a2 with hna | h2
    · rw [hna] at ha; contradiction
    · rcases h2 b1 b2 with hnb | hok
      · rw [hnb] at hb; contradiction
      · exact hok
  · intro b hne; rcases (h1 b).1.1.2 with heq | hz
    · exact False.elim (hne heq)
    · exact hz
  · intro her a; rcases (h1 a).2 with he | hok
    · rw [her] at he; contradiction
    · exact hok

def evalSet (m : Nat) (leq : Elem m → Elem m → Bool) (ap : Elem m → Elem m → Elem m)
    (erasing : Bool) (t : Term) (Γ : Nat → Elem m) : Vector Bool (m + 1) :=
  let all := List.finRange (m + 1)
  match t with
  | var i => Vector.ofFn (fun v => leq v (Γ i))
  | app f u =>
    let sf := evalSet m leq ap erasing f Γ; let su := evalSet m leq ap erasing u Γ
    Vector.ofFn (fun v => all.any (fun a => sf[a.val] && all.any (fun b => su[b.val] && leq v (ap a b))))
  | lam B =>
    if erasing then
      let sb := Vector.ofFn (fun d => evalSet m leq ap true B (pushEnv Γ d))
      Vector.ofFn (fun v => all.any (fun f => leq v f && all.all (fun d => sb[d.val][(ap f d).val])))
    else
      let sb := Vector.ofFn (fun (d : Fin m) => evalSet m leq ap false B (pushEnv Γ ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩))
      let topOk := if hm : 0 < m then (sb[0]'hm)[m] else false
      Vector.ofFn (fun v => all.any (fun f => leq v f &&
        if f == topElem m then topOk
        else (List.finRange m).all (fun (d : Fin m) => sb[d.val][(ap f ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩).val])))

theorem evalSet_sound {m : Nat} {leq : Elem m → Elem m → Bool} {ap : Elem m → Elem m → Elem m}
    {erasing : Bool} (M : ValidModel m leq ap erasing) (hm : 0 < m)
    (t : Term) (ht : erasing = true ∨ isLambdaI t = true) (Γ : Nat → Elem m) (v : Elem m)
    (hv : (evalSet m leq ap erasing t Γ)[v.val] = true) : V leq ap Γ t v := by
  induction t generalizing Γ v with
  | var i => simp only [evalSet, Vector.getElem_ofFn] at hv; exact .ofVar hv
  | app f u ihf ihu =>
    simp only [evalSet, Vector.getElem_ofFn, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hv
    obtain ⟨a, ha, b, hb, hle⟩ := hv
    exact .ofApp (ihf (ht.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).1)) Γ a ha)
      (ihu (ht.imp id (fun h => (Bool.and_eq_true _ _ |>.mp h).2)) Γ b hb) hle
  | lam B ih =>
    cases erasing with
    | true =>
      simp only [evalSet, ↓reduceIte, Vector.getElem_ofFn, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, List.all_eq_true, true_imp_iff] at hv
      obtain ⟨f, hle, hall⟩ := hv; exact .ofLam (fun d => ih (.inl rfl) (pushEnv Γ d) (ap f d) (hall d)) hle
    | false =>
      have hli : isLambdaI (lam B) = true := ht.resolve_left Bool.noConfusion
      have hliB : isLambdaI B = true := (Bool.and_eq_true _ _ |>.mp hli).2
      simp only [evalSet, Bool.false_eq_true, ↓reduceIte, Vector.getElem_ofFn, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true] at hv
      obtain ⟨f, hle, hcond⟩ := hv
      by_cases hft : f = topElem m
      · subst hft; simp only [beq_self_eq_true, ↓reduceIte, hm] at hcond
        exact (V.lam_exact_top M (ih (.inr hliB) (pushEnv Γ (botElem m)) (topElem m) hcond)).down M hle
      · rw [beq_false_of_ne hft] at hcond
        simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_imp_iff] at hcond
        refine V.lam_beta_lambdaI M rfl hli (fun d hd => ?_) hle
        have hdlt : d.val < m := by have := d.isLt; have hne : d.val ≠ m := fun h => hd (Fin.ext h); omega
        exact ih (.inr hliB) (pushEnv Γ d) (ap f d) (hcond ⟨d.val, hdlt⟩)

/-! ### Wire Tag `BPT` Parser & Sound Entrypoints (`verifyPreTrapTerm`, `verifyBlcPreTrap`, `verifyBlcPreTrapLine`) -/

def flatLeq (m : Nat) (a b : Elem m) : Bool := a.val == 0 || b.val == m || a == b
def edgesLeq (m : Nat) (edges : List (Nat × Nat)) (a b : Elem m) : Bool :=
  flatLeq m a b || edges.contains (a.val, b.val)
def flatTableApp (m : Nat) (flat : Array Nat) (a b : Elem m) : Elem m :=
  let v := flat.getD (a.val * (m + 1) + b.val) m
  if h : v < m + 1 then ⟨v, h⟩ else topElem m

def verifyPreTrapCore (u : Term) (m : Nat) (leq : Elem m → Elem m → Bool)
    (ap : Elem m → Elem m → Elem m) (erasing : Bool := false) : Bool :=
  checkValidModel m leq ap erasing && (erasing || isLambdaI u) &&
    (evalSet m leq ap erasing u (fun _ => botElem m))[m]

theorem verifyPreTrapCore_sound {u : Term} {m : Nat} {leq : Elem m → Elem m → Bool}
    {ap : Elem m → Elem m → Elem m} {erasing : Bool}
    (h : verifyPreTrapCore u m leq ap erasing = true) : ¬ HasNormalForm u := by
  simp only [verifyPreTrapCore, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hvalid, hok⟩, heval⟩ := h
  obtain ⟨hm, M⟩ := checkValidModel_sound hvalid
  exact V.noNormalForm M hm (evalSet_sound M hm u hok (fun _ => botElem m) (topElem m) heval)

structure PreTrapParams where
  k : Nat
  paths : List Path
  m : Nat
  edges : List (Nat × Nat)
  table : Array Nat

def parsePrePath (s : String) : Option Path :=
  (match s.toList with | 'r' :: rest => rest | rest => rest).mapM fun c =>
    match c with | '0' => some false | '1' => some true | _ => none
def parsePrePaths (s : String) : Option (List Path) :=
  if s == "-" then some [] else (s.splitOn ",").mapM parsePrePath
def parseEdge (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with | [aS, bS] => do return (← aS.toNat?, ← bS.toNat?) | _ => none
def parseEdges (s : String) : Option (List (Nat × Nat)) :=
  if s == "-" then some [] else (s.splitOn ",").mapM parseEdge
def parseTableDigits (m : Nat) (s : String) : Option (Array Nat) := do
  let cs := s.toList; guard (cs.length == (m + 1) * (m + 1))
  return (← cs.mapM fun c =>
    if '0' ≤ c && c ≤ '9' then let d := c.toNat - '0'.toNat; if d ≤ m then some d else none
    else none).toArray

def parsePreTrapParams : List String → Option PreTrapParams
  | [kS, pathsS, mS, edgesS, tblS] => do
    let k ← kS.toNat?; guard (k ≤ 64); let paths ← parsePrePaths pathsS
    let m ← mS.toNat?; guard (0 < m && m ≤ 9); let edges ← parseEdges edgesS
    return ⟨k, paths, m, edges, ← parseTableDigits m tblS⟩
  | _ => none

def verifyPreTrapTerm (t : Term) (params : List String) : Bool :=
  match parsePreTrapParams params with
  | none => false
  | some p => match walk (iterDev p.k t) p.paths with
    | none => false
    | some ⟨u, _⟩ =>
      let leq := edgesLeq p.m p.edges; let ap := flatTableApp p.m p.table
      verifyPreTrapCore u p.m leq ap false || verifyPreTrapCore u p.m leq ap true

theorem verifyPreTrapTerm_sound {t : Term} {params : List String}
    (h : verifyPreTrapTerm t params = true) : ¬ HasNormalForm t := by
  unfold verifyPreTrapTerm at h
  cases hp : parsePreTrapParams params with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h; cases ew : walk (iterDev p.k t) p.paths with
    | none => simp [ew] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair; simp only [ew, Bool.or_eq_true] at h
      exact backwards ((iterDevSteps p.k t).trans s) (h.elim verifyPreTrapCore_sound verifyPreTrapCore_sound)

def verifyBlcPreTrap (bits : String) (m : Nat) (leq : Elem m → Elem m → Bool)
    (ap : Elem m → Elem m → Elem m) (erasing : Bool := false)
    (k : Nat := 0) (paths : List Path := []) : Bool :=
  match parseBlc bits with
  | none => false
  | some t => match walk (iterDev k t) paths with
    | none => false | some ⟨u, _⟩ => verifyPreTrapCore u m leq ap erasing

theorem verifyBlcPreTrap_sound {bits : String} {m : Nat}
    {leq : Elem m → Elem m → Bool} {ap : Elem m → Elem m → Elem m}
    {erasing : Bool} {k : Nat} {paths : List Path}
    (h : verifyBlcPreTrap bits m leq ap erasing k paths = true) :
    ∃ t, parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcPreTrap at h
  cases ep : parseBlc bits with
  | none => rw [ep] at h; contradiction
  | some t =>
    rw [ep] at h; cases ew : walk (iterDev k t) paths with
    | none => simp [ew] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair; simp only [ew] at h
      exact ⟨t, rfl, backwards ((iterDevSteps k t).trans s) (verifyPreTrapCore_sound h)⟩

def verifyBlcPreTrapLine : List String → Bool
  | "BPT" :: bits :: params => match parseBlc bits with | none => false | some t => verifyPreTrapTerm t params
  | _ => false

theorem verifyBlcPreTrapLine_sound {args : List String}
    (h : verifyBlcPreTrapLine args = true) :
    ∃ bits params t,
      args = "BPT" :: bits :: params ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcPreTrapLine at h; split at h
  · rename_i bits params; cases ep : parseBlc bits with
    | none => simp [ep] at h
    | some t => simp only [ep] at h; exact ⟨bits, params, t, rfl, ep, verifyPreTrapTerm_sound h⟩
  · cases h

-- Benchmarks (`H_nf H_nf`, `T_AA`) + all 8 RC3 hits (LID 523137321, o45#8/15/16, o46#11/28/32/57)
#guard verifyBlcPreTrapLine ["BPT", "0100000111001110000111100001111001110100000011100111000011110000111100111010", "0", "-", "3", "-", "0003030300233333"] == true
#guard verifyBlcPreTrapLine ["BPT",
  "010001000000011110011110000111110011110011101001000000011110011110000111110011110011101010" ++
  "0001000000011110011110000111110011110011101001000000011110011110000111110011110011101010",
  "0", "-", "5", "-", "000005005205335355000505333335555555"] == true
#guard verifyBlcPreTrapLine ["BPT", "01000110100001100001110000001111100111001111010", "0", "-", "4", "-", "0000424244044042222444444"] == true
#guard verifyBlcPreTrapLine ["BPT", "010001100110100000000111100101111010011110110", "0", "-", "4", "-", "0000434334000440401444444"] == true
#guard verifyBlcPreTrapLine ["BPT", "010001101000011000000101111001100010011110110", "0", "-", "3", "-", "0003333300333333"] == true
#guard verifyBlcPreTrapLine ["BPT", "010001101000011000000101111010010111101100010", "0", "-", "3", "-", "0003023300333333"] == true
#guard verifyBlcPreTrapLine ["BPT", "0100010110101000000111001011010000101100010110", "0", "-", "5", "1:2,1:4", "000005000025000055011315000125555555"] == true
#guard verifyBlcPreTrapLine ["BPT", "0100011010000001011100000011001111101100111010", "0", "-", "3", "-", "0003033303333333"] == true
#guard verifyBlcPreTrapLine ["BPT", "0100011010000001100111001110000001110011111010", "0", "-", "4", "-", "0000400234004240222444444"] == true
#guard verifyBlcPreTrapLine ["BPT", "0100011010000110011000000001100101111101101110", "0", "-", "4", "-", "0000404444011140414444444"] == true
-- Negative `#guard`s on normalizers (`I`, `c2 c2`, `F J`, `A<G<A>>`) under both `t_HH` and `t_AA`
#guard ["0010", "0100000111001110100000011100111010",
  "01000110011000011100000011110011101000000100011001100001110000001111001110100111010",
  "0100000001111001111000011111001111001110100100000111001110000111100001111001110100000000111100111100001111100111100111010"
].all (fun b => !verifyBlcPreTrapLine ["BPT", b, "0", "-", "3", "-", "0003030300233333"] &&
                !verifyBlcPreTrapLine ["BPT", b, "0", "-", "5", "-", "000005005205335355000505333335555555"]) == true

end Limb.Theory.PreTrap
