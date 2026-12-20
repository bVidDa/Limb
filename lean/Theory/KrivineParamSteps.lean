import Theory.KrivineParamStepsCore

/-!
`KrivineParamSteps.lean` — 2-Parameter `(n, m)` Full-β `Steps` Stack-Polymorphic Krivine VM (`BKS`).

Imports `Theory.KrivineParamStepsCore` and provides `SOp`, `StepLemmaCert`, `StepsCert`,
`execSOps`, `checkStepsCert`, the ASCII wire parser, and soundness theorems:
- `verifyStepsTerm_sound`
- `verifyBlcStepsLine_sound`

Zero Mathlib, zero `sorry`, zero `axiom`, zero `partial`, zero `native_decide`,
standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Limb.Theory.KrivineParamSteps
open Limb.Trap Limb.Trap.Term Limb.Height Limb.Recurrence Limb.Verify
open Limb.Theory.WordMachines Limb.Theory.DecoratedChurch
open Limb.Theory.KrivineParam (RClose KMove LoopMode wrapN repList wrapN_add repList_add
  wrapN_lift wrapN_subst lift_lift0 WOk neutral_applyArgs kmove_pick_arg)
open Limb.Theory.CounterLoop.IndPeel (steps_subst_arg)

-- ============================================================================
-- Section 4: 2-Parameter Symbolic Full-β VM (`SOp`, `StepLemmaCert`, `StepsCert`)
-- ============================================================================

inductive SOp where
  | beta
  | unfoldWrap
  | unfoldRep
  | loArg (idx k : Nat)
  | loHead (k : Nat)
  | applyIH (env : List PTerm)
  | applyLemma (lid c d mc mc2 md : Nat) (env : List PTerm)
  | rwArg (idx : Nat) (path : List PDir) (lid c d mc mc2 md : Nat) (env : List PTerm)
  | rwHead (path : List PDir) (lid c d mc mc2 md : Nat) (env : List PTerm)
  | enterLam
  | pickRig (idx : Nat)

structure StepLemmaCert where
  lhsHead : PTerm
  lhsStk  : List PStkItem
  rhsHead : PTerm
  rhsStk  : List PStkItem
  strict  : Bool
  baseOps : List SOp
  stepOps : List SOp

structure StepsCert where
  wrappers : List Term
  lemmas   : List StepLemmaCert
  mode     : LoopMode
  preOps   : List SOp
  n0       : Nat
  initXs   : List PTerm
  invHead  : PTerm
  invStk   : List PStkItem
  loopOps  : List SOp
  stepC    : Nat
  stepD    : Nat
  nextXs   : List PTerm

def StepLemmaValid (ws : List Term) (lem : StepLemmaCert) (n m : Nat) : Prop :=
  ∀ xs rest, HStep lem.strict
    (applyArgs (lem.lhsHead.eval ws 0 n m xs) (evalStk ws 0 n m xs lem.lhsStk ++ rest))
    (applyArgs (lem.rhsHead.eval ws 0 n m xs) (evalStk ws 0 n m xs lem.rhsStk ++ rest))

def SStepRel (allowK : Bool) (ws : List Term) (n m d0 d1 : Nat) (s : Bool)
    (h0 : PTerm) (s0 : List PStkItem) (h1 : PTerm) (s1 : List PStkItem) : Prop :=
  if allowK then
    ∀ xs, KStep s (applyArgs (h0.eval ws d0 n m xs) (evalStk ws d0 n m xs s0))
                  (applyArgs (h1.eval ws d1 n m xs) (evalStk ws d1 n m xs s1))
  else
    d1 = d0 ∧ ∀ xs rest, HStep s
      (applyArgs (h0.eval ws d0 n m xs) (evalStk ws d0 n m xs s0 ++ rest))
      (applyArgs (h1.eval ws d0 n m xs) (evalStk ws d0 n m xs s1 ++ rest))

theorem SStepRel.refl {allowK ws n m d h s} : SStepRel allowK ws n m d d false h s h s := by
  cases allowK <;> simp [SStepRel]
  · exact fun _ _ => HStep.refl _
  · exact fun _ => KStep.refl _

theorem SStepRel.trans {allowK ws n m d0 d1 d2 s1 s2 h0 st0 h1 st1 h2 st2}
    (r1 : SStepRel allowK ws n m d0 d1 s1 h0 st0 h1 st1)
    (r2 : SStepRel allowK ws n m d1 d2 s2 h1 st1 h2 st2) :
    SStepRel allowK ws n m d0 d2 (s1 || s2) h0 st0 h2 st2 := by
  cases allowK <;> simp [SStepRel] at r1 r2 ⊢
  · obtain ⟨rfl, r1⟩ := r1; obtain ⟨rfl, r2⟩ := r2
    exact ⟨rfl, fun xs rest => (r1 xs rest).trans (r2 xs rest)⟩
  · exact fun xs => (r1 xs).trans (r2 xs)

theorem SStepRel.ofHStep {allowK ws n m d s h0 s0 h1 s1}
    (h : ∀ xs rest, HStep s
      (applyArgs (h0.eval ws d n m xs) (evalStk ws d n m xs s0 ++ rest))
      (applyArgs (h1.eval ws d n m xs) (evalStk ws d n m xs s1 ++ rest))) :
    SStepRel allowK ws n m d d s h0 s0 h1 s1 := by
  cases allowK <;> simp [SStepRel]
  · exact h
  · intro xs; simpa using (h xs []).toKStep

def applyStepLemOp (ws : List Term) (lem : StepLemmaCert) (c dv mc mc2 md : Nat) (env : List PTerm)
    (h : PTerm) (s : List PStkItem) (str : Bool) (d : Nat) : Option (PTerm × List PStkItem × Bool × Nat) :=
  if !pEquiv ws 60 h (lem.lhsHead.inst2 c dv mc mc2 md env 0) then none
  else (stkPrefixEquiv ws 80 s (instStk2 c dv mc mc2 md env lem.lhsStk)).map (fun tail =>
    (lem.rhsHead.inst2 c dv mc mc2 md env 0, instStk2 c dv mc mc2 md env lem.rhsStk ++ tail, str || lem.strict, d))

theorem applyStepLemOp_sound {ws} (hw : WOk ws) {lem c dv mc mc2 md env h s str d h1 s1 str1 d1 n m allowK}
    (hl : StepLemmaValid ws lem (c * n + dv) (mc * n + mc2 * m + md))
    (hop : applyStepLemOp ws lem c dv mc mc2 md env h s str d = some (h1, s1, str1, d1)) :
    d1 = d ∧ str1 = (str || lem.strict) ∧ SStepRel allowK ws n m d d lem.strict h s h1 s1 := by
  unfold applyStepLemOp at hop
  cases hpe : pEquiv ws 60 h (lem.lhsHead.inst2 c dv mc mc2 md env 0) with
  | false => rw [hpe] at hop; cases hop
  | true =>
    rw [hpe] at hop; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map] at hop
    cases hst : stkPrefixEquiv ws 80 s (instStk2 c dv mc mc2 md env lem.lhsStk) with
    | none => rw [hst] at hop; cases hop
    | some tail =>
      rw [hst] at hop; cases hop; refine ⟨rfl, rfl, SStepRel.ofHStep (fun xs rest => ?_)⟩
      rw [pEquiv_sound hw 60 hpe d n m xs, stkPrefixEquiv_sound hw 80 hst d n m xs, evalStk_append,
        eval_inst2_0 hw, eval_inst2_0 hw, evalStk_inst2 hw, evalStk_inst2 hw, List.append_assoc, List.append_assoc]
      exact hl (fun i => (env.getD i (.bvar 0)).eval ws d n m xs) (evalStk ws d n m xs tail ++ rest)

def replaceSingle (idx : Nat) (f : PTerm → Option PTerm) : List PStkItem → Option (List PStkItem)
  | [] => none
  | .single a :: ss =>
    match idx with
    | 0 => (f a).map (fun a' => .single a' :: ss)
    | k + 1 => (replaceSingle k f ss).map (fun ss' => .single a :: ss')
  | .rep a b blk :: ss =>
    match idx with
    | 0 => none
    | k + 1 => (replaceSingle k f ss).map (fun ss' => .rep a b blk :: ss')

theorem replaceSingle_sound {ws d n m xs} {f : PTerm → Option PTerm}
    (hf : ∀ {a a'}, f a = some a' → Steps (a.eval ws d n m xs) (a'.eval ws d n m xs)) :
    ∀ {idx s s'}, replaceSingle idx f s = some s' →
      ∀ hd rest, Steps (applyArgs hd (evalStk ws d n m xs s ++ rest))
                       (applyArgs hd (evalStk ws d n m xs s' ++ rest)) := by
  intro idx s
  induction s generalizing idx with
  | nil => intro _ h; simp only [replaceSingle] at h; cases h
  | cons it ss ih =>
    intro s' h hd rest
    cases it with
    | single a =>
      cases idx with
      | zero =>
        simp only [replaceSingle, Option.map] at h
        cases hfa : f a with
        | none => rw [hfa] at h; cases h
        | some a' =>
          rw [hfa] at h; cases h
          have h1 : Steps (app hd (a.eval ws d n m xs)) (app hd (a'.eval ws d n m xs)) :=
            (hf hfa).context (app hd) Beta.right
          exact (HStep.ofSteps h1).applyArgs _ |>.steps
      | succ k =>
        simp only [replaceSingle, Option.map] at h
        cases hr : replaceSingle k f ss with
        | none => rw [hr] at h; cases h
        | some ss' => rw [hr] at h; cases h; exact ih hr (app hd (a.eval ws d n m xs)) rest
    | rep a b blk =>
      cases idx with
      | zero => cases h
      | succ k =>
        simp only [replaceSingle, Option.map] at h
        cases hr : replaceSingle k f ss with
        | none => rw [hr] at h; cases h
        | some ss' =>
          rw [hr] at h; cases h
          simpa [evalStk, List.append_assoc, applyArgs_append] using
            ih hr (applyArgs hd (repList (a * n + b) (blk.map (PTerm.eval ws d n m xs)))) rest

def rwTermByLem (ws : List Term) (lem : StepLemmaCert) (c dv mc mc2 md : Nat) (env : List PTerm)
    (path : List PDir) (p : PTerm) : Option PTerm := do
  let lhs0 ← applyPArgs lem.lhsHead lem.lhsStk
  let rhs0 ← applyPArgs lem.rhsHead lem.rhsStk
  rwAtPath ws (lhs0.inst2 c dv mc mc2 md env 0) (rhs0.inst2 c dv mc mc2 md env 0) path p

theorem rwTermByLem_sound {ws} (hw : WOk ws) {lem c dv mc mc2 md env path p q n m}
    (hl : StepLemmaValid ws lem (c * n + dv) (mc * n + mc2 * m + md))
    (hr : rwTermByLem ws lem c dv mc mc2 md env path p = some q) :
    ∀ d xs, Steps (p.eval ws d n m xs) (q.eval ws d n m xs) := by
  intro d xs
  unfold rwTermByLem at hr
  simp only [Option.bind_eq_bind] at hr
  cases hlhs : applyPArgs lem.lhsHead lem.lhsStk with
  | none => rw [hlhs] at hr; cases hr
  | some lhs0 =>
    rw [hlhs] at hr
    cases hrhs : applyPArgs lem.rhsHead lem.rhsStk with
    | none => rw [hrhs] at hr; cases hr
    | some rhs0 =>
      rw [hrhs] at hr
      refine rwAtPath_sound hw (fun d' => ?_) hr d
      rw [eval_inst2_0 hw, eval_inst2_0 hw, applyPArgs_sound hlhs, applyPArgs_sound hrhs]
      simpa using (hl (fun i => (env.getD i (.bvar 0)).eval ws d' n m xs) []).steps

def execSOp (ws : List Term) (lemmas : List StepLemmaCert) (ih : Option StepLemmaCert) (allowK : Bool)
    (st : PTerm × List PStkItem × Bool × Nat) (op : SOp) : Option (PTerm × List PStkItem × Bool × Nat) :=
  let (h0, s0, str, d) := st; let (h, s) := pushApps h0 s0
  match op with
  | .beta => match h, s with | .lam b, .single a :: ss => some (b.psubst 0 a, ss, true, d) | _, _ => none
  | .unfoldWrap => match flattenWrap h with
    | .wrap _ 0 0 0 base => some (base, s, str, d)
    | .wrap wid a a2 (b + 1) base => some (unfoldOneWrap ws wid a a2 b base, s, str, d)
    | _ => none
  | .unfoldRep => match s with
    | .rep 0 0 _ :: ss => some (h, ss, str, d)
    | .rep a (b + 1) blk :: ss => some (h, blk.map .single ++ .rep a b blk :: ss, str, d)
    | _ => none
  | .loArg idx k => do
    let s' ← replaceSingle idx (loWalkP ws k) s
    some (h, s', str, d)
  | .loHead k => do
    let h' ← loWalkP ws k h
    some (h', s, str, d)
  | .applyIH env => ih.bind (fun lem => applyStepLemOp ws lem 1 0 0 1 0 env h s str d)
  | .applyLemma lid c dv mc mc2 md env =>
      (lemmas[lid]?).bind (fun lem => applyStepLemOp ws lem c dv mc mc2 md env h s str d)
  | .rwArg idx path lid c dv mc mc2 md env => do
    let lem ← lemmas[lid]?
    let s' ← replaceSingle idx (rwTermByLem ws lem c dv mc mc2 md env path) s
    some (h, s', str, d)
  | .rwHead path lid c dv mc mc2 md env => do
    let lem ← lemmas[lid]?
    let h' ← rwTermByLem ws lem c dv mc mc2 md env path h
    some (h', s, str, d)
  | .enterLam => if !allowK || !stkEmpty s then none else match h with | .lam b => some (b, [], true, d + 1) | _ => none
  | .pickRig idx => if !allowK then none else match h with
    | .bvar _ => (splitSingles idx s).map (fun (_, picked, _) => (picked, [], true, d)) | _ => none

theorem execSOp_sound {ws} (hw : WOk ws) {lemmas ih allowK st op st1 n m}
    (hL : ∀ l ∈ lemmas, ∀ n' m', StepLemmaValid ws l n' m')
    (hIH : ∀ l, ih = some l → StepLemmaValid ws l n m)
    (hop : execSOp ws lemmas ih allowK st op = some st1) :
    ∃ s', st1.2.2.1 = (st.2.2.1 || s') ∧ SStepRel allowK ws n m st.2.2.2 st1.2.2.2 s' st.1 st.2.1 st1.1 st1.2.1 := by
  obtain ⟨h0, s0, str, d⟩ := st; unfold execSOp at hop
  have hpa : ∀ d' xs rest, applyArgs ((pushApps h0 s0).1.eval ws d' n m xs) (evalStk ws d' n m xs (pushApps h0 s0).2 ++ rest) =
      applyArgs (h0.eval ws d' n m xs) (evalStk ws d' n m xs s0 ++ rest) := fun d' xs rest => by
    rw [applyArgs_append, pushApps_sound, ← applyArgs_append]
  have hpaK : ∀ d' xs, applyArgs ((pushApps h0 s0).1.eval ws d' n m xs) (evalStk ws d' n m xs (pushApps h0 s0).2) =
      applyArgs (h0.eval ws d' n m xs) (evalStk ws d' n m xs s0) := fun d' xs => pushApps_sound ws d' n m xs h0 s0
  cases hp : pushApps h0 s0 with
  | mk h s =>
  dsimp only at hop; rw [hp] at hop hpa hpaK; dsimp only at hop hpa hpaK
  cases op with
  | beta =>
    cases h with
    | lam b =>
      cases s with
      | nil => cases hop
      | cons it ss =>
        cases it with
        | single a =>
          cases hop; refine ⟨true, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
          rw [← hpa]; simp only [PTerm.eval, evalStk, List.cons_append, applyArgs]
          rw [eval_psubst hw b a (Nat.zero_le d)]; exact (HStep.ofHead .root).applyArgs _
        | rep _ _ _ => cases hop
    | _ => cases hop
  | unfoldWrap =>
    cases hf : flattenWrap h with
    | wrap wid a a2 b base =>
      cases b with
      | zero => cases a with
        | zero => cases a2 with
          | zero =>
            rw [hf] at hop; cases hop; refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
            rw [← hpa, ← eval_flattenWrap ws d n m xs h, hf]; simp [PTerm.eval, wrapN]; exact .refl _
          | succ _ => rw [hf] at hop; cases hop
        | succ _ => rw [hf] at hop; cases hop
      | succ b' =>
        rw [hf] at hop; simp only at hop; cases hop; refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
        rw [← hpa, ← eval_flattenWrap ws d n m xs h, hf, ← eval_unfoldOneWrap hw]; exact .refl _
    | _ => rw [hf] at hop; cases hop
  | unfoldRep =>
    cases s with
    | nil => cases hop
    | cons it ss =>
      cases it with
      | single _ => cases hop
      | rep a b blk =>
        cases b with
        | zero => cases a with
          | zero =>
            cases hop; refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
            rw [← hpa]; simp [evalStk, repList]; exact .refl _
          | succ _ => cases hop
        | succ b' =>
          simp only at hop; cases hop; refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
          rw [← hpa]; simp [evalStk, evalStk_append, evalStk_map_single, repList, List.append_assoc]; exact .refl _
  | loArg idx k =>
    simp only [Option.bind_eq_bind] at hop
    cases hr : replaceSingle idx (loWalkP ws k) s with
    | none => rw [hr] at hop; cases hop
    | some s' =>
      rw [hr] at hop; cases hop
      refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
      rw [← hpa]
      exact .ofSteps (replaceSingle_sound (fun h => loWalkP_sound hw h d n m xs) hr _ rest)
  | loHead k =>
    simp only [Option.bind_eq_bind] at hop
    cases hr : loWalkP ws k h with
    | none => rw [hr] at hop; cases hop
    | some h' =>
      rw [hr] at hop; cases hop
      refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
      rw [← hpa]
      exact (HStep.ofSteps (loWalkP_sound hw hr d n m xs)).applyArgs _
  | applyIH env =>
    dsimp only at hop
    cases ih with
    | none => cases hop
    | some lem =>
      simp only [Option.bind_some] at hop; obtain ⟨h1, s1, str1, d1⟩ := st1
      have hvalid : StepLemmaValid ws lem (1 * n + 0) (0 * n + 1 * m + 0) := by
        simpa using hIH lem rfl
      obtain ⟨rfl, rfl, hr⟩ := applyStepLemOp_sound (allowK := allowK) (n := n) (m := m) hw hvalid hop
      refine ⟨lem.strict, rfl, ?_⟩
      cases allowK <;> simp [SStepRel] at hr ⊢
      · intro xs rest; rw [← hpa]; exact hr xs rest
      · intro xs; rw [← hpaK]; exact hr xs
  | applyLemma lid c dv mc mc2 md env =>
    dsimp only at hop
    cases hg : lemmas[lid]? with
    | none => rw [hg] at hop; cases hop
    | some lem =>
      rw [hg] at hop; simp only [Option.bind_some] at hop; obtain ⟨h1, s1, str1, d1⟩ := st1
      obtain ⟨rfl, rfl, hr⟩ := applyStepLemOp_sound (allowK := allowK) (n := n) (m := m) hw (hL lem (List.mem_of_getElem? hg) _ _) hop
      refine ⟨lem.strict, rfl, ?_⟩
      cases allowK <;> simp [SStepRel] at hr ⊢
      · intro xs rest; rw [← hpa]; exact hr xs rest
      · intro xs; rw [← hpaK]; exact hr xs
  | rwArg idx path lid c dv mc mc2 md env =>
    dsimp only at hop; simp only [Option.bind_eq_bind] at hop
    cases hg : lemmas[lid]? with
    | none => rw [hg] at hop; cases hop
    | some lem =>
      rw [hg] at hop; simp only [Option.bind_some] at hop
      cases hr : replaceSingle idx (rwTermByLem ws lem c dv mc mc2 md env path) s with
      | none => rw [hr] at hop; cases hop
      | some s' =>
        rw [hr] at hop; cases hop
        refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
        rw [← hpa]
        exact .ofSteps (replaceSingle_sound (fun h => rwTermByLem_sound hw (hL lem (List.mem_of_getElem? hg) _ _) h d xs) hr _ rest)
  | rwHead path lid c dv mc mc2 md env =>
    dsimp only at hop; simp only [Option.bind_eq_bind] at hop
    cases hg : lemmas[lid]? with
    | none => rw [hg] at hop; cases hop
    | some lem =>
      rw [hg] at hop; simp only [Option.bind_some] at hop
      cases hr : rwTermByLem ws lem c dv mc mc2 md env path h with
      | none => rw [hr] at hop; cases hop
      | some h' =>
        rw [hr] at hop; cases hop
        refine ⟨false, by simp, SStepRel.ofHStep (fun xs rest => ?_)⟩
        rw [← hpa]
        exact (HStep.ofSteps (rwTermByLem_sound hw (hL lem (List.mem_of_getElem? hg) _ _) hr d xs)).applyArgs _
  | enterLam =>
    cases allowK with
    | false => cases hop
    | true =>
      cases hs : stkEmpty s with
      | false => rw [hs] at hop; cases hop
      | true =>
        rw [hs] at hop; cases h with
        | lam b =>
          cases hop; refine ⟨true, by simp, ?_⟩; simp only [SStepRel, ↓reduceIte]
          intro xs; rw [← hpaK, stkEmpty_sound hs]; exact .ofKMove .lam
        | _ => cases hop
  | pickRig idx =>
    cases allowK with
    | false => cases hop
    | true =>
      cases h with
      | bvar i =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map] at hop
        cases hsp : splitSingles idx s with
        | none => rw [hsp] at hop; cases hop
        | some r =>
          rw [hsp] at hop; obtain ⟨pre, picked, suf⟩ := r; cases hop
          refine ⟨true, by simp, ?_⟩; simp only [SStepRel, ↓reduceIte]
          intro xs; rw [← hpaK, splitSingles_sound hsp]
          exact KStep.ofRClose (kmove_pick_arg .var (pre.map (PTerm.eval ws d n m xs)) (evalStk ws d n m xs suf))
      | _ => cases hop

def execSOps (ws : List Term) (lemmas : List StepLemmaCert) (ih : Option StepLemmaCert) (allowK : Bool)
    (st : PTerm × List PStkItem × Bool × Nat) : List SOp → Option (PTerm × List PStkItem × Bool × Nat)
  | [] => some st
  | op :: ops => (execSOp ws lemmas ih allowK st op).bind (fun st' => execSOps ws lemmas ih allowK st' ops)

theorem execSOps_sound {ws} (hw : WOk ws) {lemmas ih allowK n m}
    (hL : ∀ l ∈ lemmas, ∀ n' m', StepLemmaValid ws l n' m')
    (hIH : ∀ l, ih = some l → StepLemmaValid ws l n m) :
    ∀ {ops st st1}, execSOps ws lemmas ih allowK st ops = some st1 →
      ∃ s', st1.2.2.1 = (st.2.2.1 || s') ∧ SStepRel allowK ws n m st.2.2.2 st1.2.2.2 s' st.1 st.2.1 st1.1 st1.2.1
  | [], st, st1, h => by cases h; exact ⟨false, by simp, SStepRel.refl⟩
  | op :: ops, st, st1, h => by
    simp only [execSOps] at h
    cases h1 : execSOp ws lemmas ih allowK st op with
    | none => rw [h1] at h; cases h
    | some stm =>
      rw [h1] at h
      obtain ⟨s1, hs1, hr1⟩ := execSOp_sound hw hL hIH h1
      obtain ⟨s2, hs2, hr2⟩ := execSOps_sound hw hL hIH h
      exact ⟨s1 || s2, by rw [hs2, hs1, Bool.or_assoc], hr1.trans hr2⟩

def checkStepMatch (ws : List Term) (allowTail : Bool) (h : PTerm) (s : List PStkItem) (eh : PTerm) (es : List PStkItem) : Bool :=
  let (h', s') := pushApps h s; let (eh', es') := pushApps eh es
  if !pEquiv ws 60 h' eh' then false else match stkPrefixEquiv ws 80 s' es' with | none => false | some tail => allowTail || stkEmpty tail

theorem checkStepMatch_sound {ws} (hw : WOk ws) {allowTail h s eh es} (hc : checkStepMatch ws allowTail h s eh es = true) :
    ∃ tail, (allowTail = true ∨ stkEmpty tail = true) ∧
      ∀ d n m xs, applyArgs (h.eval ws d n m xs) (evalStk ws d n m xs s) =
        applyArgs (eh.eval ws d n m xs) (evalStk ws d n m xs es ++ evalStk ws d n m xs tail) := by
  unfold checkStepMatch at hc
  cases hp1 : pushApps h s with | mk h' s' =>
  cases hp2 : pushApps eh es with | mk eh' es' =>
  rw [hp1, hp2] at hc; dsimp only at hc
  cases hpe : pEquiv ws 60 h' eh' with
  | false => rw [hpe] at hc; cases hc
  | true =>
    rw [hpe] at hc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    cases hst : stkPrefixEquiv ws 80 s' es' with
    | none => rw [hst] at hc; cases hc
    | some tail =>
      rw [hst] at hc; refine ⟨tail, Bool.or_eq_true_iff.mp hc, fun d n m xs => ?_⟩
      have hpa1 := pushApps_sound ws d n m xs h s; rw [hp1] at hpa1
      have hpa2 := pushApps_sound ws d n m xs eh es; rw [hp2] at hpa2
      rw [← hpa1, pEquiv_sound hw 60 hpe d n m xs, stkPrefixEquiv_sound hw 80 hst d n m xs,
        applyArgs_append, hpa2, ← applyArgs_append]

def checkStepLemCase (ws : List Term) (proved : List StepLemmaCert) (ih : Option StepLemmaCert)
    (c dv : Nat) (lem : StepLemmaCert) (ops : List SOp) : Bool :=
  match execSOps ws proved ih false (lem.lhsHead.shiftN c dv, shiftNStk c dv lem.lhsStk, false, 0) ops with
  | some (eh, es, estr, _) => (!lem.strict || estr) && checkStepMatch ws false eh es (lem.rhsHead.shiftN c dv) (shiftNStk c dv lem.rhsStk)
  | none => false

theorem checkStepLemCase_sound {ws} (hw : WOk ws) {proved ih c dv lem ops n m}
    (hP : ∀ l ∈ proved, ∀ n' m', StepLemmaValid ws l n' m')
    (hIH : ∀ l, ih = some l → StepLemmaValid ws l n m)
    (hc : checkStepLemCase ws proved ih c dv lem ops = true) : StepLemmaValid ws lem (c * n + dv) m := by
  unfold checkStepLemCase at hc
  cases hrun : execSOps ws proved ih false (lem.lhsHead.shiftN c dv, shiftNStk c dv lem.lhsStk, false, 0) ops with
  | none => rw [hrun] at hc; cases hc
  | some r =>
    obtain ⟨eh, es, estr, ed⟩ := r; rw [hrun] at hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨tail, htail, hm⟩ := checkStepMatch_sound hw hc.2
    simp only [Bool.false_eq_true, false_or] at htail
    obtain ⟨s', hs', rfl, hrel⟩ := execSOps_sound hw hP hIH hrun
    intro xs rest
    have h1 := hrel xs rest
    dsimp only at h1
    have hm' := hm 0 n m xs
    rw [stkEmpty_sound htail, List.append_nil] at hm'
    have h2 : applyArgs (eh.eval ws 0 n m xs) (evalStk ws 0 n m xs es ++ rest) =
        applyArgs ((lem.rhsHead.shiftN c dv).eval ws 0 n m xs) (evalStk ws 0 n m xs (shiftNStk c dv lem.rhsStk) ++ rest) := by
      rw [applyArgs_append, hm', ← applyArgs_append]
    rw [h2, eval_shiftN, eval_shiftN, evalStk_shiftN, evalStk_shiftN] at h1
    exact h1.weaken (fun h => by simp [h] at hc; simp [hc.1] at hs'; exact hs')

def checkStepLemmas (ws : List Term) (proved : List StepLemmaCert) : List StepLemmaCert → Bool
  | [] => true
  | l :: ls => checkStepLemCase ws proved none 0 0 l l.baseOps &&
               checkStepLemCase ws proved (some l) 1 1 l l.stepOps &&
               checkStepLemmas ws (proved ++ [l]) ls

theorem checkStepLemmas_sound {ws} (hw : WOk ws) : ∀ {ls proved},
    (∀ l ∈ proved, ∀ n' m', StepLemmaValid ws l n' m') →
    checkStepLemmas ws proved ls = true → ∀ l ∈ proved ++ ls, ∀ n' m', StepLemmaValid ws l n' m'
  | [], _, hP, _ => by simpa using hP
  | l :: ls, proved, hP, hc => by
    simp only [checkStepLemmas, Bool.and_eq_true] at hc; obtain ⟨⟨hb, hs⟩, hrest⟩ := hc
    have hl : ∀ n' m', StepLemmaValid ws l n' m' := fun n' m' => by
      induction n' with
      | zero => simpa using checkStepLemCase_sound hw hP (fun _ h => by cases h) hb (n := 0) (m := m')
      | succ k ih => simpa using checkStepLemCase_sound hw hP (fun _ h => by cases h; exact ih) hs (n := k) (m := m')
    have hP' : ∀ x ∈ proved ++ [l], ∀ n' m', StepLemmaValid ws x n' m' := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hP x h
      · simp at h; rw [h]; exact hl
    simpa [List.append_assoc] using checkStepLemmas_sound hw hP' hrest

def checkStepsCert (c : StepsCert) (init : Term) : Bool :=
  if !(c.wrappers.all (closed 1) && checkStepLemmas c.wrappers [] c.lemmas) then false else
  let preOk := match execSOps c.wrappers c.lemmas none true (.fromTerm init, [], false, 0) c.preOps with
    | some (eh, es, _, _) => checkStepMatch c.wrappers (c.mode == .wMode) eh es
        (c.invHead.inst2 0 c.n0 0 0 0 c.initXs 0) (instStk2 0 c.n0 0 0 0 c.initXs c.invStk)
    | none => false
  let loopOk := match execSOps c.wrappers c.lemmas none (c.mode == .kMode) (c.invHead, c.invStk, false, 0) c.loopOps with
    | some (eh, es, estr, _) => estr && checkStepMatch c.wrappers (c.mode == .wMode) eh es
        (c.invHead.inst2 c.stepC c.stepD 0 0 0 c.nextXs 0) (instStk2 c.stepC c.stepD 0 0 0 c.nextXs c.invStk)
    | none => false
  preOk && loopOk

theorem checkStepsCert_sound {c : StepsCert} {init : Term} (hc : checkStepsCert c init = true) :
    ¬ HasNormalForm init := by
  unfold checkStepsCert at hc
  cases hW : c.wrappers.all (closed 1) <;> cases hL : checkStepLemmas c.wrappers [] c.lemmas <;> simp [hW, hL] at hc
  have hw : WOk c.wrappers := fun i => by
    simp only [List.getD]; cases hg : c.wrappers[i]? with
    | none => rfl | some w => exact (List.all_eq_true.mp hW) w (List.mem_of_getElem? hg)
  have hLems : ∀ l ∈ c.lemmas, ∀ n' m', StepLemmaValid c.wrappers l n' m' := by
    simpa using checkStepLemmas_sound hw (fun _ h => by cases h) hL
  obtain ⟨hPre, hLoop⟩ := hc
  cases hpr : execSOps c.wrappers c.lemmas none true (.fromTerm init, [], false, 0) c.preOps with
  | none => rw [hpr] at hPre; cases hPre
  | some rp =>
    obtain ⟨peh, pes, _, pd⟩ := rp; rw [hpr] at hPre
    obtain ⟨ptail, hptail, hpm⟩ := checkStepMatch_sound hw hPre
    obtain ⟨_, _, hpreRel⟩ := execSOps_sound hw hLems (fun _ h => by cases h) hpr (n := 0) (m := 0)
    have rPre := hpreRel (fun _ => .var 0)
    have hpm' := hpm pd 0 0 (fun _ => .var 0)
    rw [eval_fromTerm, hpm', eval_inst2_0 hw, evalStk_inst2 hw] at rPre
    simp only [evalStk, applyArgs, Nat.zero_mul, Nat.zero_add] at rPre
    let xs0 : Nat → Term := fun i => (c.initXs.getD i (.bvar 0)).eval c.wrappers pd 0 0 (fun _ => .var 0)
    intro hnf; have hnf0 := kstep_hasNF rPre hnf
    cases hm : c.mode with
    | kMode =>
      rw [hm] at hptail hLoop; simp at hptail hLoop
      rw [stkEmpty_sound hptail, List.append_nil] at hnf0
      cases hlr : execSOps c.wrappers c.lemmas none true (c.invHead, c.invStk, false, 0) c.loopOps with
      | none => rw [hlr] at hLoop; cases hLoop
      | some rl =>
        obtain ⟨leh, les, lstr, ld⟩ := rl; rw [hlr] at hLoop; simp only [Bool.and_eq_true] at hLoop
        obtain ⟨ltail, hltail, hlm⟩ := checkStepMatch_sound hw hLoop.2; simp at hltail
        refine kstep_chain (fun (st : Nat × (Nat → Term)) =>
            applyArgs (c.invHead.eval c.wrappers 0 st.1 0 st.2) (evalStk c.wrappers 0 st.1 0 st.2 c.invStk))
          (fun ⟨n, xs⟩ => ?_) (c.n0, xs0) hnf0
        obtain ⟨s', hs', hloopRel⟩ := execSOps_sound hw hLems (fun _ h => by cases h) hlr (n := n) (m := 0)
        simp only [hLoop.1, Bool.false_or] at hs'; subst hs'
        have rL := hloopRel xs
        dsimp only at rL
        have hlm' := hlm ld n 0 xs
        rw [stkEmpty_sound hltail, List.append_nil] at hlm'
        rw [hlm', eval_inst2_0 hw, evalStk_inst2 hw] at rL
        simp only [Nat.zero_mul, Nat.zero_add] at rL
        exact ⟨(c.stepC * n + c.stepD, fun i => (c.nextXs.getD i (.bvar 0)).eval c.wrappers ld n 0 xs), rL⟩
    | wMode =>
      rw [hm, show (LoopMode.wMode == LoopMode.kMode) = false from rfl] at hLoop
      cases hlr : execSOps c.wrappers c.lemmas none false (c.invHead, c.invStk, false, 0) c.loopOps with
      | none => rw [hlr] at hLoop; cases hLoop
      | some rl =>
        obtain ⟨leh, les, lstr, ld⟩ := rl; rw [hlr] at hLoop; simp only [Bool.and_eq_true] at hLoop
        obtain ⟨ltail, _, hlm⟩ := checkStepMatch_sound hw hLoop.2
        refine kstep_chain (fun (st : Nat × (Nat → Term) × List Term) =>
            applyArgs (c.invHead.eval c.wrappers 0 st.1 0 st.2.1) (evalStk c.wrappers 0 st.1 0 st.2.1 c.invStk ++ st.2.2))
          (fun ⟨n, xs, rest⟩ => ?_) (c.n0, xs0, evalStk c.wrappers pd 0 0 (fun _ => .var 0) ptail) hnf0
        obtain ⟨s', hs', rfl, hloopRel⟩ := execSOps_sound hw hLems (fun _ h => by cases h) hlr (n := n) (m := 0)
        simp only [hLoop.1, Bool.false_or] at hs'; subst hs'
        have rL := hloopRel xs rest
        dsimp only at rL
        have hlm' := hlm 0 n 0 xs
        have h2 : applyArgs (leh.eval c.wrappers 0 n 0 xs) (evalStk c.wrappers 0 n 0 xs les ++ rest) =
            applyArgs ((c.invHead.inst2 c.stepC c.stepD 0 0 0 c.nextXs 0).eval c.wrappers 0 n 0 xs)
              (evalStk c.wrappers 0 n 0 xs (instStk2 c.stepC c.stepD 0 0 0 c.nextXs c.invStk) ++ (evalStk c.wrappers 0 n 0 xs ltail ++ rest)) := by
          rw [applyArgs_append, hlm', ← applyArgs_append, List.append_assoc]
        rw [h2, eval_inst2_0 hw, evalStk_inst2 hw] at rL
        simp only [Nat.zero_mul, Nat.zero_add] at rL
        exact ⟨(c.stepC * n + c.stepD,
          fun i => (c.nextXs.getD i (.bvar 0)).eval c.wrappers 0 n 0 xs,
          evalStk c.wrappers 0 n 0 xs ltail ++ rest), rL.toKStep⟩

-- ============================================================================
-- Section 5: Total ASCII Wire Parser (`BKS <bits> <payload...>`) & Soundness
-- ============================================================================

private def parseOpenBlc (d : Nat) (bits : String) : Option Term := do
  let cs := bits.toList
  let (t, rest) ← parseBlcAux (cs.length + 1) cs d
  guard rest.isEmpty
  return t

private def parsePTerm : Nat → List String → Option (PTerm × List String)
  | 0, _ => none
  | _ + 1, "b" :: iS :: r => do return (.bvar (← iS.toNat?), r)
  | _ + 1, "t" :: iS :: r => do return (.tvar (← iS.toNat?), r)
  | _ + 1, "c" :: bits :: r => do return (.fromTerm (← parseBlc bits), r)
  | f + 1, "l" :: r => do let (b, r1) ← parsePTerm f r; return (.lam b, r1)
  | f + 1, "a" :: r => do let (fn, r1) ← parsePTerm f r; let (a, r2) ← parsePTerm f r1; return (.app fn a, r2)
  | f + 1, "w" :: wS :: aS :: bS :: r => do
      let wid ← wS.toNat?; let a ← aS.toNat?; let b ← bS.toNat?
      let (base, r1) ← parsePTerm f r
      return (.wrap wid a 0 b base, r1)
  | f + 1, "w2" :: wS :: aS :: a2S :: bS :: r => do
      let wid ← wS.toNat?; let a ← aS.toNat?; let a2 ← a2S.toNat?; let b ← bS.toNat?
      let (base, r1) ← parsePTerm f r
      return (.wrap wid a a2 b base, r1)
  | _, _ => none

private def parsePTermList (f : Nat) : Nat → List String → Option (List PTerm × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parsePTerm f r; let (xs, r2) ← parsePTermList f k r1; return (x :: xs, r2)

private def parsePTermVec (f : Nat) : List String → Option (List PTerm × List String)
  | kS :: r => do parsePTermList f (← kS.toNat?) r
  | [] => none

private def parsePStkItem (f : Nat) : List String → Option (PStkItem × List String)
  | "s" :: r => do let (t, r1) ← parsePTerm f r; return (.single t, r1)
  | "r" :: aS :: bS :: r => do
      let a ← aS.toNat?; let b ← bS.toNat?
      let (blk, r1) ← parsePTermVec f r
      return (.rep a b blk, r1)
  | _ => none

private def parsePStkList (f : Nat) : Nat → List String → Option (List PStkItem × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parsePStkItem f r; let (xs, r2) ← parsePStkList f k r1; return (x :: xs, r2)

private def parsePStkVec (f : Nat) : List String → Option (List PStkItem × List String)
  | kS :: r => do parsePStkList f (← kS.toNat?) r
  | [] => none

private def parsePath (s : String) : Option (List PDir) :=
  if s == "-" then some []
  else s.toList.mapM (fun c => match c with
    | 'L' => some .dLam | '0' => some .dAppL | '1' => some .dAppR | 'W' => some .dWrap | _ => none)

private def parseSOp (f : Nat) : List String → Option (SOp × List String)
  | "B" :: r => some (.beta, r)
  | "UW" :: r => some (.unfoldWrap, r)
  | "UR" :: r => some (.unfoldRep, r)
  | "LA" :: iS :: kS :: r => do return (.loArg (← iS.toNat?) (← kS.toNat?), r)
  | "LH" :: kS :: r => do return (.loHead (← kS.toNat?), r)
  | "IH" :: r => do let (env, r1) ← parsePTermVec f r; return (.applyIH env, r1)
  | "AL" :: lidS :: cS :: dS :: r => do
      let lid ← lidS.toNat?; let c ← cS.toNat?; let dv ← dS.toNat?
      let (env, r1) ← parsePTermVec f r
      return (.applyLemma lid c dv 0 0 0 env, r1)
  | "AL2" :: lidS :: cS :: dS :: mcS :: mc2S :: mdS :: r => do
      let lid ← lidS.toNat?; let c ← cS.toNat?; let dv ← dS.toNat?
      let mc ← mcS.toNat?; let mc2 ← mc2S.toNat?; let md ← mdS.toNat?
      let (env, r1) ← parsePTermVec f r
      return (.applyLemma lid c dv mc mc2 md env, r1)
  | "RA" :: iS :: pS :: lidS :: cS :: dS :: r => do
      let idx ← iS.toNat?; let path ← parsePath pS
      let lid ← lidS.toNat?; let c ← cS.toNat?; let dv ← dS.toNat?
      let (env, r1) ← parsePTermVec f r
      return (.rwArg idx path lid c dv 0 0 0 env, r1)
  | "RH" :: pS :: lidS :: cS :: dS :: r => do
      let path ← parsePath pS
      let lid ← lidS.toNat?; let c ← cS.toNat?; let dv ← dS.toNat?
      let (env, r1) ← parsePTermVec f r
      return (.rwHead path lid c dv 0 0 0 env, r1)
  | "EL" :: r => some (.enterLam, r)
  | "PR" :: idxS :: r => do return (.pickRig (← idxS.toNat?), r)
  | _ => none

private def parseSOpList (f : Nat) : Nat → List String → Option (List SOp × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parseSOp f r; let (xs, r2) ← parseSOpList f k r1; return (x :: xs, r2)

private def parseSOpVec (f : Nat) : List String → Option (List SOp × List String)
  | kS :: r => do parseSOpList f (← kS.toNat?) r
  | [] => none

private def parseStepLemmaCert (f : Nat) (r : List String) : Option (StepLemmaCert × List String) := do
  let (lhsHead, r1) ← parsePTerm f r
  let (lhsStk, r2) ← parsePStkVec f r1
  let (rhsHead, r3) ← parsePTerm f r2
  let (rhsStk, r4) ← parsePStkVec f r3
  let (strict, r5) ← match r4 with | "0" :: tl => some (false, tl) | "1" :: tl => some (true, tl) | _ => none
  let (baseOps, r6) ← parseSOpVec f r5
  let (stepOps, r7) ← parseSOpVec f r6
  return ({ lhsHead, lhsStk, rhsHead, rhsStk, strict, baseOps, stepOps }, r7)

private def parseStepLemmaList (f : Nat) : Nat → List String → Option (List StepLemmaCert × List String)
  | 0, r => some ([], r)
  | k + 1, r => do let (x, r1) ← parseStepLemmaCert f r; let (xs, r2) ← parseStepLemmaList f k r1; return (x :: xs, r2)

private def parseWrapperList : Nat → List String → Option (List Term × List String)
  | 0, r => some ([], r)
  | k + 1, bS :: r => do let w ← parseOpenBlc 1 bS; let (ws, r1) ← parseWrapperList k r; return (w :: ws, r1)
  | _ + 1, [] => none

def parseStepsCert (tokens : List String) : Option StepsCert := do
  let f := tokens.length + 1
  let (nw, r1) ← match tokens with | nS :: tl => (nS.toNat?).map (·, tl) | [] => none
  let (wrappers, r2) ← parseWrapperList nw r1
  let (nl, r3) ← match r2 with | nS :: tl => (nS.toNat?).map (·, tl) | [] => none
  let (lemmas, r4) ← parseStepLemmaList f nl r3
  let (mode, r5) ← match r4 with | "K" :: tl => some (.kMode, tl) | "W" :: tl => some (.wMode, tl) | _ => none
  let (preOps, r6) ← parseSOpVec f r5
  let (n0, r7) ← match r6 with | nS :: tl => (nS.toNat?).map (·, tl) | [] => none
  let (initXs, r8) ← parsePTermVec f r7
  let (invHead, r9) ← parsePTerm f r8
  let (invStk, r10) ← parsePStkVec f r9
  let (loopOps, r11) ← parseSOpVec f r10
  let (stepC, r12) ← match r11 with | s :: tl => (s.toNat?).map (·, tl) | [] => none
  let (stepD, r13) ← match r12 with | s :: tl => (s.toNat?).map (·, tl) | [] => none
  let (nextXs, r14) ← parsePTermVec f r13
  guard r14.isEmpty
  return { wrappers, lemmas, mode, preOps, n0, initXs, invHead, invStk, loopOps, stepC, stepD, nextXs }

def verifyStepsTerm (t : Term) (rest : List String) : Bool :=
  match parseStepsCert rest with | none => false | some cert => checkStepsCert cert t

theorem verifyStepsTerm_sound {t : Term} {rest : List String}
    (h : verifyStepsTerm t rest = true) : ¬ HasNormalForm t := by
  unfold verifyStepsTerm at h
  cases hp : parseStepsCert rest with
  | none => simp [hp] at h
  | some cert => simp only [hp] at h; exact checkStepsCert_sound h

def verifyBlcStepsLine (args : List String) : Bool :=
  match args with
  | "BKS" :: bits :: rest =>
    match parseBlc bits with | none => false | some t => verifyStepsTerm t rest
  | _ => false

theorem verifyBlcStepsLine_sound {args : List String}
    (h : verifyBlcStepsLine args = true) :
    ∃ bits rest t, args = "BKS" :: bits :: rest ∧ parseBlc bits = some t ∧ ¬ HasNormalForm t := by
  unfold verifyBlcStepsLine at h
  split at h
  · rename_i bits rest
    cases hp : parseBlc bits with
    | none => simp [hp] at h
    | some t => simp only [hp] at h; exact ⟨bits, rest, t, rfl, hp, verifyStepsTerm_sound h⟩
  · cases h


end Limb.Theory.KrivineParamSteps
