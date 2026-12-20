import Verify
import Height
import Recurrence
import Theory.DecoratedChurch
import Theory.WordMachinesCore
import Theory.KrivineParam
import Theory.CounterLoopIndPeel

/-!
`KrivineParamStepsCore.lean` — 2-Parameter `(n, m)` Full-β `Steps` Stack-Polymorphic Krivine Engine (`BKS`).

Extends `Limb.Theory.KrivineParam` (`BKP`) with:
1. `HStep` / `KStep`: interleaving strict `Head` / `KMove` steps with arbitrary full-β `Steps`
   (100% pure-β, sound for BOTH `λK` and `λI` via lexicographic `(nf_size, Stops)` well-foundedness).
2. 2-parameter `(n, m)` `Wrap` (`a * n + a2 * m + b`) and universally quantified 2-parameter
   inductive lemmas `StepLemmaValid ws lem n m` (`∀ n m env rest`).
3. `SOp.loArg` / `SOp.loHead`: symbolic leftmost-outermost full-β reduction inside stack arguments
   or head terms (including congruence through `Wrap` via `steps_subst_arg`).
4. `SOp.rwArg` / `SOp.rwHead`: full-β congruence rewriting using any proved inductive lemma at an
   arbitrary subterm path inside stack arguments or head terms.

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
-- Section 1: `HStep` & `KStep` Soundness (Full-β Steps + Strict KMove/Head)
-- ============================================================================

inductive HStep : Bool → Term → Term → Prop where
  | ofSteps : Steps t u → HStep false t u
  | ofHead  : Head t u → HStep true t u
  | trans   : HStep s1 t u → HStep s2 u v → HStep (s1 || s2) t v

theorem HStep.refl (t : Term) : HStep false t t := .ofSteps .refl

theorem HStep.steps : ∀ {s t u}, HStep s t u → Steps t u
  | _, _, _, .ofSteps p => p
  | _, _, _, .ofHead h => .next h.beta .refl
  | _, _, _, .trans p q => p.steps.trans q.steps

theorem HStep.weaken : ∀ {s1 s2 t u}, (s2 = true → s1 = true) → HStep s1 t u → HStep s2 t u
  | true, true, _, _, _, p => p
  | false, false, _, _, _, p => p
  | true, false, _, _, _, p => .ofSteps p.steps
  | false, true, _, _, h, _ => by cases h rfl

theorem HStep.appL (a : Term) : ∀ {s f g}, HStep s f g → HStep s (app f a) (app g a)
  | _, _, _, .ofSteps p => .ofSteps (p.context (fun x => app x a) Beta.left)
  | _, _, _, .ofHead h => .ofHead (.left h)
  | _, _, _, .trans p q => .trans (p.appL a) (q.appL a)

theorem HStep.applyArgs {s f g} (h : HStep s f g) (rest : List Term) :
    HStep s (applyArgs f rest) (applyArgs g rest) := by
  induction rest generalizing f g with
  | nil => exact h
  | cons a _ ih => exact ih (h.appL a)

inductive KStep : Bool → Term → Term → Prop where
  | ofSteps : Steps t u → KStep false t u
  | ofKMove : KMove t u → KStep true t u
  | trans   : KStep s1 t u → KStep s2 u v → KStep (s1 || s2) t v
  | relax   : KStep true t u → KStep false t u

theorem KStep.refl (t : Term) : KStep false t t := .ofSteps .refl

theorem HStep.toKStep : ∀ {s t u}, HStep s t u → KStep s t u
  | _, _, _, .ofSteps p => .ofSteps p
  | _, _, _, .ofHead h => .ofKMove (.head h)
  | _, _, _, .trans p q => .trans p.toKStep q.toKStep

theorem KStep.ofRClose : ∀ {s t u}, RClose KMove s t u → KStep s t u
  | _, _, _, .refl => .ofSteps .refl
  | _, _, _, .step m r => by simpa using KStep.trans (.ofKMove m) (KStep.ofRClose r)
  | _, _, _, .relax r => .relax (KStep.ofRClose r)

theorem kstep_measure : ∀ {s t u}, KStep s t u →
    ∀ {m1 m2 v}, Steps t v → Normal v → Recurrence.size v ≤ m1 → Stops t m2 →
    ∃ m1' m2' v', Steps u v' ∧ Normal v' ∧ Recurrence.size v' ≤ m1' ∧ Stops u m2' ∧
      (m1' < m1 ∨ (m1' = m1 ∧ (if s then m2' < m2 else m2' ≤ m2))) := by
  intro s t u hk
  induction hk with
  | ofSteps p =>
    intro m1 m2 v sv nfv le hs
    obtain ⟨_, r, z⟩ := confluence p sv
    rw [← Recurrence.same z nfv] at r
    obtain ⟨k, kle, hk⟩ := hs.mono p
    exact ⟨m1, k, v, r, nfv, le, hk, .inr ⟨rfl, kle⟩⟩
  | ofKMove km =>
    intro m1 m2 v sv nfv le hs
    cases km with
    | head hp =>
      obtain ⟨_, r, z⟩ := confluence (.next hp.beta .refl) sv
      rw [← Recurrence.same z nfv] at r
      obtain ⟨k, klt, hk⟩ := hs.tail hp
      exact ⟨m1, k, v, r, nfv, le, hk, .inr ⟨rfl, klt⟩⟩
    | lam =>
      obtain ⟨b', rfl, sb⟩ := splitLam sv rfl
      have nfb : Normal b' := fun ⟨_, q⟩ => nfv ⟨_, .body q⟩
      obtain ⟨k, hk⟩ := Height.standard ⟨b', sb, nfb⟩
      exact ⟨Recurrence.size b', k, b', sb, nfb, Nat.le_refl _, hk,
        .inl (by rw [Recurrence.size] at le; omega)⟩
    | rig hn =>
      obtain ⟨_, a', rfl, _, sa⟩ := splitApp sv rfl hn
      have nfa : Normal a' := fun ⟨_, q⟩ => nfv ⟨_, .right q⟩
      obtain ⟨k, hk⟩ := Height.standard ⟨a', sa, nfa⟩
      exact ⟨Recurrence.size a', k, a', sa, nfa, Nat.le_refl _, hk,
        .inl (by rw [Recurrence.size] at le; omega)⟩
    | rigL hn =>
      obtain ⟨f', _, rfl, sf, _⟩ := splitApp sv rfl hn
      have nff : Normal f' := fun ⟨_, q⟩ => nfv ⟨_, .left q⟩
      obtain ⟨k, hk⟩ := Height.standard ⟨f', sf, nff⟩
      exact ⟨Recurrence.size f', k, f', sf, nff, Nat.le_refl _, hk,
        .inl (by rw [Recurrence.size] at le; omega)⟩
  | @trans s1 _ _ s2 _ _ _ ih1 ih2 =>
    intro m1 m2 v sv nfv le hs
    obtain ⟨m1a, m2a, va, sa, nfa, lea, hsa, hord1⟩ := ih1 sv nfv le hs
    obtain ⟨m1b, m2b, vb, sb, nfb, leb, hsb, hord2⟩ := ih2 sa nfa lea hsa
    refine ⟨m1b, m2b, vb, sb, nfb, leb, hsb, ?_⟩
    rcases hord1 with hlt1 | ⟨rfl, h1⟩
    · rcases hord2 with hlt2 | ⟨rfl, _⟩
      · exact .inl (Nat.lt_trans hlt2 hlt1)
      · exact .inl hlt1
    · rcases hord2 with hlt2 | ⟨rfl, h2⟩
      · exact .inl hlt2
      · right; refine ⟨rfl, ?_⟩
        cases s1 <;> cases s2 <;> simp at h1 h2 ⊢ <;> omega
  | relax _ ih =>
    intro m1 m2 v sv nfv le hs
    obtain ⟨m1', m2', v', s', nf', le', hs', hord⟩ := ih sv nfv le hs
    refine ⟨m1', m2', v', s', nf', le', hs', ?_⟩
    rcases hord with hlt | ⟨rfl, hlt⟩
    · exact .inl hlt
    · exact .inr ⟨rfl, Nat.le_of_lt hlt⟩

theorem kstep_hasNF {s t u} (hk : KStep s t u) (h : HasNormalForm t) : HasNormalForm u := by
  obtain ⟨v, sv, nfv⟩ := h
  obtain ⟨k, hs⟩ := Height.standard ⟨v, sv, nfv⟩
  obtain ⟨_, _, v', sv', nfv', _, _, _⟩ := kstep_measure hk sv nfv (Nat.le_refl _) hs
  exact ⟨v', sv', nfv'⟩

theorem kstep_chain {α : Type} (P : α → Term) (step : ∀ a, ∃ b, KStep true (P a) (P b)) (a : α) :
    ¬ HasNormalForm (P a) := by
  intro hnf
  obtain ⟨v, sv, nfv⟩ := hnf
  obtain ⟨k, hs⟩ := Height.standard ⟨v, sv, nfv⟩
  suffices ∀ m1 m2 a v, Steps (P a) v → Normal v → Recurrence.size v ≤ m1 → Stops (P a) m2 → False by
    exact this (Recurrence.size v) k a v sv nfv (Nat.le_refl _) hs
  intro m1; induction m1 using Nat.strongRecOn with | ind m1 ih1 =>
  intro m2; induction m2 using Nat.strongRecOn with | ind m2 ih2 =>
  intro a v sv nfv le hs
  obtain ⟨b, hb⟩ := step a
  obtain ⟨m1', m2', v', sv', nfv', le', hs', hord⟩ := kstep_measure hb sv nfv le hs
  rcases hord with hlt1 | ⟨rfl, hlt2⟩
  · exact ih1 m1' hlt1 m2' b v' sv' nfv' le' hs'
  · exact ih2 m2' hlt2 b v' sv' nfv' le' hs'

-- ============================================================================
-- Section 2: 2-Parameter `(n, m)` `PTerm`, `PStkItem`, Semantics & Equivalence
-- ============================================================================

inductive PTerm where
  | bvar (i : Nat)
  | tvar (i : Nat)
  | lam  (b : PTerm)
  | app  (f a : PTerm)
  | wrap (wid a a2 b : Nat) (base : PTerm)
  deriving DecidableEq

inductive PStkItem where
  | single (t : PTerm)
  | rep    (a b : Nat) (blk : List PTerm)
  deriving DecidableEq

def PTerm.fromTerm : Term → PTerm
  | .var i => .bvar i
  | .lam b => .lam (fromTerm b)
  | .app f a => .app (fromTerm f) (fromTerm a)

def PTerm.plift (cut : Nat) : PTerm → PTerm
  | .bvar i => .bvar (if i < cut then i else i + 1)
  | .tvar i => .tvar i
  | .lam b => .lam (b.plift (cut + 1))
  | .app f a => .app (f.plift cut) (a.plift cut)
  | .wrap wid a a2 b base => .wrap wid a a2 b (base.plift cut)

def PTerm.plift0 : Nat → PTerm → PTerm
  | 0, t => t
  | k + 1, t => (plift0 k t).plift 0

def PTerm.psubst : PTerm → Nat → PTerm → PTerm
  | .bvar i, k, u => if i < k then .bvar i else if i == k then u else .bvar (i - 1)
  | .tvar i, _, _ => .tvar i
  | .lam b, k, u => .lam (b.psubst (k + 1) (u.plift 0))
  | .app f a, k, u => .app (f.psubst k u) (a.psubst k u)
  | .wrap wid a a2 b base, k, u => .wrap wid a a2 b (base.psubst k u)

def PTerm.inst2 (c dv mc mc2 md : Nat) (env : List PTerm) (bd : Nat) : PTerm → PTerm
  | .bvar i => .bvar i
  | .tvar i => (env.getD i (.bvar 0)).plift0 bd
  | .lam b => .lam (b.inst2 c dv mc mc2 md env (bd + 1))
  | .app f a => .app (f.inst2 c dv mc mc2 md env bd) (a.inst2 c dv mc mc2 md env bd)
  | .wrap wid a a2 b base =>
      .wrap wid (a * c + a2 * mc) (a2 * mc2) (a * dv + a2 * md + b) (base.inst2 c dv mc mc2 md env bd)

def instStk2 (c dv mc mc2 md : Nat) (env : List PTerm) : List PStkItem → List PStkItem
  | [] => []
  | .single t :: ss => .single (t.inst2 c dv mc mc2 md env 0) :: instStk2 c dv mc mc2 md env ss
  | .rep a b blk :: ss =>
      .rep (a * c) (a * dv + b) (blk.map (PTerm.inst2 c dv mc mc2 md env 0)) :: instStk2 c dv mc mc2 md env ss

def PTerm.shiftN (c dv : Nat) : PTerm → PTerm
  | .lam b => .lam (b.shiftN c dv)
  | .app f a => .app (f.shiftN c dv) (a.shiftN c dv)
  | .wrap wid a a2 b base => .wrap wid (a * c) a2 (a * dv + b) (base.shiftN c dv)
  | p => p

def shiftNStk (c dv : Nat) : List PStkItem → List PStkItem
  | [] => []
  | .single t :: ss => .single (t.shiftN c dv) :: shiftNStk c dv ss
  | .rep a b blk :: ss => .rep (a * c) (a * dv + b) (blk.map (PTerm.shiftN c dv)) :: shiftNStk c dv ss

def PTerm.eval (ws : List Term) (d n m : Nat) (xs : Nat → Term) : PTerm → Term
  | .bvar i => .var i
  | .tvar i => lift0 d (xs i)
  | .lam b => .lam (b.eval ws (d + 1) n m xs)
  | .app f a => .app (f.eval ws d n m xs) (a.eval ws d n m xs)
  | .wrap wid a a2 b base => wrapN (ws.getD wid (.var 0)) (a * n + a2 * m + b) (base.eval ws d n m xs)

def evalStk (ws : List Term) (d n m : Nat) (xs : Nat → Term) : List PStkItem → List Term
  | [] => []
  | .single t :: ss => t.eval ws d n m xs :: evalStk ws d n m xs ss
  | .rep a b blk :: ss => repList (a * n + b) (blk.map (PTerm.eval ws d n m xs)) ++ evalStk ws d n m xs ss

theorem lin_eq (a c dv n b : Nat) : a * c * n + (a * dv + b) = a * (c * n + dv) + b := by
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem lin2_eq (a a2 c dv mc mc2 md n m b : Nat) :
    (a * c + a2 * mc) * n + a2 * mc2 * m + (a * dv + a2 * md + b) =
    a * (c * n + dv) + a2 * (mc * n + mc2 * m + md) + b := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem linN_eq (a a2 c dv n m b : Nat) :
    a * c * n + a2 * m + (a * dv + b) = a * (c * n + dv) + a2 * m + b := by
  rw [Nat.mul_add, Nat.mul_assoc]; omega

theorem evalStk_append (ws d n m xs s1 s2) :
    evalStk ws d n m xs (s1 ++ s2) = evalStk ws d n m xs s1 ++ evalStk ws d n m xs s2 := by
  induction s1 with | nil => rfl | cons it _ ih => cases it <;> simp [evalStk, ih, List.append_assoc]

theorem eval_fromTerm (ws d n m xs) (t : Term) : (PTerm.fromTerm t).eval ws d n m xs = t := by
  induction t generalizing d with
  | var _ => rfl | lam _ ih => exact congrArg lam (ih _) | app _ _ f a => simp [PTerm.fromTerm, PTerm.eval, f, a]

theorem eval_plift {ws} (hw : WOk ws) (e : PTerm) :
    ∀ {d cut} (_ : cut ≤ d) n m xs, (e.plift cut).eval ws (d + 1) n m xs = lift cut (e.eval ws d n m xs) := by
  induction e with
  | bvar _ => intros; simp [PTerm.plift, PTerm.eval, lift]
  | tvar _ => intro _ _ hle _ _ _; simp [PTerm.plift, PTerm.eval, lift_lift0 hle]
  | lam _ ih => intro _ _ hle _ _ _; exact congrArg lam (ih (Nat.succ_le_succ hle) _ _ _)
  | app _ _ f a => intro _ _ hle _ _ _; simp only [PTerm.plift, PTerm.eval, lift, f hle, a hle]
  | wrap wid _ _ _ _ ih => intro _ _ hle _ _ _; simp only [PTerm.plift, PTerm.eval, ih hle, wrapN_lift (hw wid)]

theorem eval_plift0 {ws} (hw : WOk ws) (e : PTerm) (d bd n m xs) :
    (e.plift0 bd).eval ws (d + bd) n m xs = lift0 bd (e.eval ws d n m xs) := by
  induction bd with | zero => rfl | succ bd ih => rw [PTerm.plift0, ← Nat.add_assoc, eval_plift hw _ (Nat.zero_le _), ih]; rfl

theorem eval_psubst {ws} (hw : WOk ws) (e : PTerm) :
    ∀ (u : PTerm) {d k} (_ : k ≤ d) n m xs,
      (e.psubst k u).eval ws d n m xs = subst k (u.eval ws d n m xs) (e.eval ws (d + 1) n m xs) := by
  induction e with
  | bvar i =>
    intro u d k _ n m xs; simp only [PTerm.psubst, PTerm.eval, subst]
    by_cases h1 : i < k; · simp [h1, PTerm.eval]
    by_cases h2 : i = k; · subst h2; simp [h1]
    simp [h1, h2, beq_false_of_ne h2, PTerm.eval]
  | tvar _ => intro _ _ _ hle _ _ _; simp [PTerm.psubst, PTerm.eval, ← lift_lift0 hle, sub_lift]
  | lam _ ih => intro u d _ hle _ _ _; simp only [PTerm.psubst, PTerm.eval, subst]; rw [ih _ (Nat.succ_le_succ hle), eval_plift hw u (Nat.zero_le d)]
  | app _ _ f a => intro u _ _ hle _ _ _; simp only [PTerm.psubst, PTerm.eval, subst, f u hle, a u hle]
  | wrap wid _ _ _ _ ih => intro u _ _ hle _ _ _; simp only [PTerm.psubst, PTerm.eval, ih u hle, wrapN_subst (hw wid)]

theorem eval_inst2 {ws} (hw : WOk ws) (c dv mc mc2 md d n m xs) (env : List PTerm) : ∀ (bd : Nat) (p : PTerm),
    (p.inst2 c dv mc mc2 md env bd).eval ws (d + bd) n m xs =
      p.eval ws bd (c * n + dv) (mc * n + mc2 * m + md) (fun i => (env.getD i (.bvar 0)).eval ws d n m xs) := by
  intro bd p; induction p generalizing bd with
  | bvar _ => rfl
  | tvar _ => exact eval_plift0 hw _ d bd n m xs
  | lam _ ih => exact congrArg lam (ih (bd + 1))
  | app _ _ f a => simp only [PTerm.inst2, PTerm.eval, f, a]
  | wrap _ _ _ _ _ ih => simp only [PTerm.inst2, PTerm.eval, ih, lin2_eq]

theorem eval_inst2_0 {ws} (hw : WOk ws) (c dv mc mc2 md d n m xs env) (p : PTerm) :
    (p.inst2 c dv mc mc2 md env 0).eval ws d n m xs =
      p.eval ws 0 (c * n + dv) (mc * n + mc2 * m + md) (fun i => (env.getD i (.bvar 0)).eval ws d n m xs) :=
  eval_inst2 hw c dv mc mc2 md d n m xs env 0 p

theorem evalStk_inst2 {ws} (hw : WOk ws) (c dv mc mc2 md d n m xs env) (s : List PStkItem) :
    evalStk ws d n m xs (instStk2 c dv mc mc2 md env s) =
      evalStk ws 0 (c * n + dv) (mc * n + mc2 * m + md) (fun i => (env.getD i (.bvar 0)).eval ws d n m xs) s := by
  induction s with
  | nil => rfl
  | cons it _ ih => cases it with
    | single t => simp only [instStk2, evalStk, ih]; exact congrArg (· :: _) (eval_inst2_0 hw c dv mc mc2 md d n m xs env t)
    | rep _ _ blk =>
      have hm : blk.map (PTerm.eval ws d n m xs ∘ PTerm.inst2 c dv mc mc2 md env 0) =
          blk.map (PTerm.eval ws 0 (c * n + dv) (mc * n + mc2 * m + md) (fun i => (env.getD i (.bvar 0)).eval ws d n m xs)) :=
        List.map_congr_left (fun t _ => eval_inst2_0 hw c dv mc mc2 md d n m xs env t)
      simp only [instStk2, evalStk, ih, List.map_map, hm, lin_eq]

theorem eval_shiftN (ws c dv d n m xs) (p : PTerm) :
    (p.shiftN c dv).eval ws d n m xs = p.eval ws d (c * n + dv) m xs := by
  induction p generalizing d with
  | bvar _ | tvar _ => rfl
  | lam _ ih => exact congrArg lam (ih _)
  | app _ _ f a => simp only [PTerm.shiftN, PTerm.eval, f, a]
  | wrap _ _ _ _ _ ih => simp only [PTerm.shiftN, PTerm.eval, ih, linN_eq]

theorem evalStk_shiftN (ws c dv d n m xs) (s : List PStkItem) :
    evalStk ws d n m xs (shiftNStk c dv s) = evalStk ws d (c * n + dv) m xs s := by
  induction s with
  | nil => rfl
  | cons it _ ih => cases it with
    | single _ => simp only [shiftNStk, evalStk, ih, eval_shiftN]
    | rep _ _ blk =>
      have hm : blk.map (PTerm.eval ws d n m xs ∘ PTerm.shiftN c dv) = blk.map (PTerm.eval ws d (c * n + dv) m xs) :=
        List.map_congr_left (fun t _ => eval_shiftN ws c dv d n m xs t)
      simp only [shiftNStk, evalStk, ih, List.map_map, hm, lin_eq]

def flattenWrap : PTerm → PTerm
  | .wrap wid a a2 b base => match flattenWrap base with
    | .wrap wid2 a' a2' b2 base2 =>
        if wid == wid2 then .wrap wid (a + a') (a2 + a2') (b + b2) base2
        else .wrap wid a a2 b (.wrap wid2 a' a2' b2 base2)
    | inner => .wrap wid a a2 b inner
  | other => other

theorem eval_flattenWrap (ws d n m xs) (p : PTerm) :
    (flattenWrap p).eval ws d n m xs = p.eval ws d n m xs := by
  induction p with
  | wrap wid a a2 b base ih =>
    simp only [flattenWrap]; generalize flattenWrap base = inner at ih ⊢; cases inner with
    | wrap wid2 a' a2' b2 base2 =>
      by_cases hw : wid == wid2
      · simp only [hw, ↓reduceIte, PTerm.eval] at ih ⊢
        rw [← ih, beq_iff_eq.mp hw, ← wrapN_add]; congr 1; rw [Nat.add_mul, Nat.add_mul]; omega
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, PTerm.eval]; rw [← ih]; rfl
    | _ => simp only [PTerm.eval]; rw [← ih]; rfl
  | _ => rfl

def unfoldOneWrap (ws : List Term) (wid a a2 b : Nat) (base : PTerm) : PTerm :=
  (PTerm.fromTerm (ws.getD wid (.var 0))).psubst 0 (.wrap wid a a2 b base)

theorem eval_unfoldOneWrap {ws} (hw : WOk ws) (wid a a2 b base d n m xs) :
    (unfoldOneWrap ws wid a a2 b base).eval ws d n m xs = (PTerm.wrap wid a a2 (b + 1) base).eval ws d n m xs := by
  rw [unfoldOneWrap, eval_psubst hw _ _ (Nat.zero_le d), eval_fromTerm]; simp [PTerm.eval, wrapN]

def pEquiv (ws : List Term) : Nat → PTerm → PTerm → Bool
  | 0, p, q => p == q
  | fuel + 1, p0, q0 =>
    if p0 == q0 then true else let p := flattenWrap p0; let q := flattenWrap q0; if p == q then true else match p, q with
    | .wrap _ 0 0 0 base, _ => pEquiv ws fuel base q
    | _, .wrap _ 0 0 0 base => pEquiv ws fuel p base
    | .wrap w1 a1 m1 b1 base1, .wrap w2 a2 m2 b2 base2 =>
      if w1 == w2 && a1 == a2 && m1 == m2 then
        if b1 == b2 then pEquiv ws fuel base1 base2
        else if b1 > b2 then pEquiv ws fuel (.wrap w1 0 0 (b1 - b2) base1) base2
        else pEquiv ws fuel base1 (.wrap w2 0 0 (b2 - b1) base2)
      else if b1 > 0 then pEquiv ws fuel (unfoldOneWrap ws w1 a1 m1 (b1 - 1) base1) q
      else if b2 > 0 then pEquiv ws fuel p (unfoldOneWrap ws w2 a2 m2 (b2 - 1) base2) else false
    | .wrap w1 a1 m1 (b1 + 1) base1, _ => pEquiv ws fuel (unfoldOneWrap ws w1 a1 m1 b1 base1) q
    | _, .wrap w2 a2 m2 (b2 + 1) base2 => pEquiv ws fuel p (unfoldOneWrap ws w2 a2 m2 b2 base2)
    | .lam b1, .lam b2 => pEquiv ws fuel b1 b2
    | .app f1 a1, .app f2 a2 => pEquiv ws fuel f1 f2 && pEquiv ws fuel a1 a2
    | _, _ => false

theorem pEquiv_sound {ws} (hw : WOk ws) : ∀ fuel {p q : PTerm},
    pEquiv ws fuel p q = true → ∀ d n m xs, p.eval ws d n m xs = q.eval ws d n m xs := by
  intro fuel; induction fuel with
  | zero => intro _ _ h _ _ _ _; rw [beq_iff_eq.mp h]
  | succ fuel ih =>
    intro p0 q0 h d n m xs; unfold pEquiv at h; by_cases heq0 : p0 == q0; · rw [beq_iff_eq.mp heq0]
    simp only [heq0, Bool.false_eq_true, ↓reduceIte] at h
    rw [← eval_flattenWrap ws d n m xs p0, ← eval_flattenWrap ws d n m xs q0]
    generalize flattenWrap p0 = p at h ⊢; generalize flattenWrap q0 = q at h ⊢
    by_cases heq : p == q; · rw [beq_iff_eq.mp heq]
    simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; split at h
    · simpa [PTerm.eval, wrapN] using ih h d n m xs
    · simpa [PTerm.eval, wrapN] using ih h d n m xs
    · next w1 a1 m1 b1 base1 w2 a2 m2 b2 base2 _ _ =>
      split at h
      · rename_i hwa; simp only [Bool.and_eq_true, beq_iff_eq] at hwa; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hwa; split at h
        · rename_i hbe; rw [beq_iff_eq.mp hbe]; exact congrArg (wrapN _ _) (ih h d n m xs)
        · split at h
          · have he := ih h d n m xs; simp only [PTerm.eval, Nat.zero_mul, Nat.zero_add] at he ⊢; rw [← he, ← wrapN_add]; congr 1; omega
          · have he := ih h d n m xs; simp only [PTerm.eval, Nat.zero_mul, Nat.zero_add] at he ⊢; rw [he, ← wrapN_add]; congr 1; omega
      · split at h
        · have hu := eval_unfoldOneWrap hw w1 a1 m1 (b1 - 1) base1 d n m xs; rw [show b1 - 1 + 1 = b1 by omega] at hu; rw [← hu, ih h d n m xs]
        · split at h
          · have hu := eval_unfoldOneWrap hw w2 a2 m2 (b2 - 1) base2 d n m xs; rw [show b2 - 1 + 1 = b2 by omega] at hu; rw [← hu, ← ih h d n m xs]
          · cases h
    · rw [← eval_unfoldOneWrap hw, ih h d n m xs]
    · rw [← eval_unfoldOneWrap hw, ← ih h d n m xs]
    · exact congrArg lam (ih h (d + 1) n m xs)
    · simp only [Bool.and_eq_true] at h; simp only [PTerm.eval, ih h.1 d n m xs, ih h.2 d n m xs]
    · cases h

def blkEquiv (ws : List Term) : List PTerm → List PTerm → Bool
  | [], [] => true
  | x :: xs, y :: ys => pEquiv ws 40 x y && blkEquiv ws xs ys
  | _, _ => false

theorem blkEquiv_sound {ws} (hw : WOk ws) {b1 b2} (heq : blkEquiv ws b1 b2 = true) (d n m xs) :
    b1.map (PTerm.eval ws d n m xs) = b2.map (PTerm.eval ws d n m xs) := by
  induction b1 generalizing b2 with
  | nil => cases b2 with | nil => rfl | cons _ _ => cases heq
  | cons _ _ ih => cases b2 with | nil => cases heq | cons _ _ =>
    simp only [blkEquiv, Bool.and_eq_true] at heq; simp only [List.map_cons, pEquiv_sound hw 40 heq.1 d n m xs, ih heq.2]

def stkPrefixEquiv (ws : List Term) : Nat → List PStkItem → List PStkItem → Option (List PStkItem)
  | 0, _, _ => none
  | fuel + 1, cur, pat => match cur, pat with
    | cur, [] => some cur
    | cur, .rep 0 0 _ :: pat => stkPrefixEquiv ws fuel cur pat
    | .rep 0 0 _ :: cur, pat => stkPrefixEquiv ws fuel cur pat
    | .single t1 :: cur, .single t2 :: pat => if pEquiv ws 40 t1 t2 then stkPrefixEquiv ws fuel cur pat else none
    | .rep a1 b1 blk1 :: cur, .rep a2 b2 blk2 :: pat =>
      if blkEquiv ws blk1 blk2 && a1 == a2 then
        if b1 == b2 then stkPrefixEquiv ws fuel cur pat
        else if b1 > b2 then stkPrefixEquiv ws fuel (.rep 0 (b1 - b2) blk1 :: cur) pat
        else stkPrefixEquiv ws fuel cur (.rep 0 (b2 - b1) blk2 :: pat)
      else none
    | .rep a (b + 1) blk :: cur, p :: pat => stkPrefixEquiv ws fuel (blk.map PStkItem.single ++ .rep a b blk :: cur) (p :: pat)
    | c :: cur, .rep a (b + 1) blk :: pat => stkPrefixEquiv ws fuel (c :: cur) (blk.map PStkItem.single ++ .rep a b blk :: pat)
    | _, _ => none

theorem evalStk_map_single (ws d n m xs) (blk : List PTerm) :
    evalStk ws d n m xs (blk.map PStkItem.single) = blk.map (PTerm.eval ws d n m xs) := by
  induction blk with | nil => rfl | cons _ _ ih => simp [evalStk, ih]

theorem stkPrefixEquiv_sound {ws} (hw : WOk ws) : ∀ fuel {cur pat tail},
    stkPrefixEquiv ws fuel cur pat = some tail →
    ∀ d n m xs, evalStk ws d n m xs cur = evalStk ws d n m xs pat ++ evalStk ws d n m xs tail := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro cur pat tail h d n m xs; simp only [stkPrefixEquiv] at h; split at h
    · cases h; rfl
    · simpa [evalStk, repList] using ih h d n m xs
    · simpa [evalStk, repList] using ih h d n m xs
    · split at h
      · rename_i hpe; simp [evalStk, pEquiv_sound hw 40 hpe d n m xs, ih h d n m xs]
      · cases h
    · split at h
      · rename_i hba; simp only [Bool.and_eq_true, beq_iff_eq] at hba; obtain ⟨hb, rfl⟩ := hba; split at h
        · rename_i hbe; simp only [evalStk, List.append_assoc, blkEquiv_sound hw hb d n m xs, beq_iff_eq.mp hbe, ih h d n m xs]
        · split at h
          · have h1 := ih h d n m xs; simp only [evalStk, Nat.zero_mul, Nat.zero_add] at h1 ⊢
            rw [← blkEquiv_sound hw hb d n m xs, List.append_assoc, ← h1, ← List.append_assoc, ← repList_add]
            exact congrArg (fun k => repList k _ ++ _) (by omega)
          · rename_i hne hngt; have : _ ≠ _ := fun he => hne (beq_iff_eq.mpr he)
            have h1 := ih h d n m xs; simp only [evalStk, Nat.zero_mul, Nat.zero_add] at h1 ⊢
            rw [blkEquiv_sound hw hb d n m xs, h1, ← List.append_assoc, ← List.append_assoc, ← repList_add]
            exact congrArg (fun k => repList k _ ++ _ ++ _) (by omega)
      · cases h
    · simpa [evalStk, evalStk_append, evalStk_map_single, repList, List.append_assoc] using ih h d n m xs
    · simpa [evalStk, evalStk_append, evalStk_map_single, repList, List.append_assoc] using ih h d n m xs
    · cases h

def stkEmpty : List PStkItem → Bool
  | [] => true
  | .rep 0 0 _ :: ss => stkEmpty ss
  | _ => false

theorem stkEmpty_sound {ws d n m xs} : ∀ {s}, stkEmpty s = true → evalStk ws d n m xs s = []
  | [], _ => rfl
  | .rep 0 0 _ :: _, h => by simp [evalStk, repList]; exact stkEmpty_sound h
  | .rep 0 (_ + 1) _ :: _, h | .rep (_ + 1) _ _ :: _, h | .single _ :: _, h => by cases h

def pushApps : PTerm → List PStkItem → PTerm × List PStkItem
  | .app f a, s => pushApps f (.single a :: s)
  | h, s => (h, s)

theorem pushApps_sound (ws d n m xs) : ∀ (h : PTerm) (s : List PStkItem),
    applyArgs ((pushApps h s).1.eval ws d n m xs) (evalStk ws d n m xs (pushApps h s).2) =
      applyArgs (h.eval ws d n m xs) (evalStk ws d n m xs s)
  | .app f a, s => by simpa [pushApps, evalStk, applyArgs, PTerm.eval] using pushApps_sound ws d n m xs f (.single a :: s)
  | .bvar _, _ | .tvar _, _ | .lam _, _ | .wrap _ _ _ _ _, _ => rfl

def splitSingles : Nat → List PStkItem → Option (List PTerm × PTerm × List PStkItem)
  | 0, .single a :: ss => some ([], a, ss)
  | idx + 1, .single a :: ss => (splitSingles idx ss).map (fun (pre, p, suf) => (a :: pre, p, suf))
  | _, _ => none

theorem splitSingles_sound {ws d n m xs} : ∀ {idx s pre p suf},
    splitSingles idx s = some (pre, p, suf) →
    evalStk ws d n m xs s = pre.map (PTerm.eval ws d n m xs) ++ p.eval ws d n m xs :: evalStk ws d n m xs suf
  | 0, .single a :: ss, _, _, _, h => by cases h; rfl
  | idx + 1, .single a :: ss, pre, p, suf, h => by
    simp only [splitSingles, Option.map] at h
    cases hs : splitSingles idx ss with
    | none => rw [hs] at h; cases h
    | some r => rw [hs] at h; obtain ⟨pr, pk, sf⟩ := r; cases h; simp [evalStk, splitSingles_sound hs]
  | _, [], _, _, _, h | _, .rep _ _ _ :: _, _, _, _, h => by simp only [splitSingles] at h; cases h

-- ============================================================================
-- Section 3: Symbolic Full-β `loStepP`, `loWalkP`, & Congruence Rewriting
-- ============================================================================

theorem steps_wrapN {w : Term} {k : Nat} {a b : Term} (h : Steps a b) :
    Steps (wrapN w k a) (wrapN w k b) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact steps_subst_arg 0 ih w

def loStepP (ws : List Term) : Nat → PTerm → Option PTerm
  | 0, _ => none
  | fuel + 1, .app f a =>
    match flattenWrap f with
    | .lam b => some (b.psubst 0 a)
    | .wrap wid wa wm (wb + 1) base =>
      match loStepP ws fuel (.app (unfoldOneWrap ws wid wa wm wb base) a) with
      | some res => some res
      | none =>
        match loStepP ws fuel f with
        | some f' => some (.app f' a)
        | none => match loStepP ws fuel a with | some a' => some (.app f a') | none => none
    | .wrap _ 0 0 0 base =>
      match loStepP ws fuel (.app base a) with
      | some res => some res
      | none =>
        match loStepP ws fuel f with
        | some f' => some (.app f' a)
        | none => match loStepP ws fuel a with | some a' => some (.app f a') | none => none
    | _ =>
      match loStepP ws fuel f with
      | some f' => some (.app f' a)
      | none => match loStepP ws fuel a with | some a' => some (.app f a') | none => none
  | fuel + 1, .lam b => (loStepP ws fuel b).map .lam
  | fuel + 1, .wrap wid wa wm wb base => (loStepP ws fuel base).map (.wrap wid wa wm wb)
  | _ + 1, .bvar _ | _ + 1, .tvar _ => none

theorem loStepP_sound {ws} (hw : WOk ws) : ∀ fuel {p q : PTerm},
    loStepP ws fuel p = some q → ∀ d n m xs, Steps (p.eval ws d n m xs) (q.eval ws d n m xs) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro p q h d n m xs
    cases p with
    | bvar _ | tvar _ => cases h
    | lam b =>
      simp only [loStepP, Option.map] at h
      cases hb : loStepP ws fuel b with
      | none => rw [hb] at h; cases h
      | some b' => rw [hb] at h; cases h; exact (ih hb (d + 1) n m xs).context lam Beta.body
    | wrap wid wa wm wb base =>
      simp only [loStepP, Option.map] at h
      cases hb : loStepP ws fuel base with
      | none => rw [hb] at h; cases h
      | some b' => rw [hb] at h; cases h; exact steps_wrapN (ih hb d n m xs)
    | app f a =>
      have fallback : ∀ {q}, (match loStepP ws fuel f with
          | some f' => some (PTerm.app f' a)
          | none => match loStepP ws fuel a with | some a' => some (.app f a') | none => none) = some q →
          Steps (app (f.eval ws d n m xs) (a.eval ws d n m xs)) (q.eval ws d n m xs) := by
        intro q hfb
        cases hf : loStepP ws fuel f with
        | some f' => rw [hf] at hfb; cases hfb; exact (ih hf d n m xs).context (fun x => app x _) Beta.left
        | none =>
          rw [hf] at hfb
          cases ha : loStepP ws fuel a with
          | none => rw [ha] at hfb; cases hfb
          | some a' => rw [ha] at hfb; cases hfb; exact (ih ha d n m xs).context (app _) Beta.right
      simp only [loStepP] at h
      cases hfl : flattenWrap f with
      | lam b =>
        rw [hfl] at h; cases h
        have hfeq : f.eval ws d n m xs = lam (b.eval ws (d + 1) n m xs) := by
          rw [← eval_flattenWrap ws d n m xs f, hfl]; rfl
        rw [PTerm.eval, hfeq, eval_psubst hw b a (Nat.zero_le d)]
        exact .next .root .refl
      | wrap wid wa wm wb base =>
        rw [hfl] at h
        cases wb with
        | zero =>
          cases wa with
          | zero =>
            cases wm with
            | zero =>
              simp only at h
              cases h1 : loStepP ws fuel (.app base a) with
              | some res =>
                rw [h1] at h; cases h
                have hfeq : f.eval ws d n m xs = base.eval ws d n m xs := by
                  rw [← eval_flattenWrap ws d n m xs f, hfl]; simp [PTerm.eval, wrapN]
                rw [PTerm.eval, hfeq]; exact ih h1 d n m xs
              | none => rw [h1] at h; exact fallback h
            | succ _ => simp only at h; exact fallback h
          | succ _ => simp only at h; exact fallback h
        | succ wb' =>
          simp only at h
          cases h1 : loStepP ws fuel (.app (unfoldOneWrap ws wid wa wm wb' base) a) with
          | some res =>
            rw [h1] at h; cases h
            have hfeq : f.eval ws d n m xs = (unfoldOneWrap ws wid wa wm wb' base).eval ws d n m xs := by
              rw [← eval_flattenWrap ws d n m xs f, hfl, eval_unfoldOneWrap hw]
            rw [PTerm.eval, hfeq]; exact ih h1 d n m xs
          | none => rw [h1] at h; exact fallback h
      | bvar _ | tvar _ | app _ _ => rw [hfl] at h; simp only at h; exact fallback h

def loWalkP (ws : List Term) : Nat → PTerm → Option PTerm
  | 0, p => some p
  | k + 1, p => match loStepP ws 60 p with | none => none | some q => loWalkP ws k q

theorem loWalkP_sound {ws} (hw : WOk ws) : ∀ {k p q},
    loWalkP ws k p = some q → ∀ d n m xs, Steps (p.eval ws d n m xs) (q.eval ws d n m xs)
  | 0, _, _, h, _, _, _, _ => by cases h; exact .refl
  | k + 1, p, q, h, d, n, m, xs => by
    simp only [loWalkP] at h
    cases hs : loStepP ws 60 p with
    | none => rw [hs] at h; cases h
    | some mid => rw [hs] at h; exact (loStepP_sound hw 60 hs d n m xs).trans (loWalkP_sound hw h d n m xs)

inductive PDir where | dLam | dAppL | dAppR | dWrap deriving DecidableEq

def applyPArgs (h : PTerm) : List PStkItem → Option PTerm
  | [] => some h
  | .single a :: ss => applyPArgs (.app h a) ss
  | .rep 0 0 _ :: ss => applyPArgs h ss
  | _ => none

theorem applyPArgs_sound {ws d n m xs} {s : List PStkItem} : ∀ {h p},
    applyPArgs h s = some p → p.eval ws d n m xs = applyArgs (h.eval ws d n m xs) (evalStk ws d n m xs s) := by
  induction s with
  | nil => intro h p hp; cases hp; rfl
  | cons it ss ih =>
    intro h p hp
    cases it with
    | single a => simpa [evalStk, applyArgs, PTerm.eval] using ih hp
    | rep a b blk =>
      cases a with
      | zero => cases b with | zero => simpa [evalStk, repList] using ih hp | succ _ => cases hp
      | succ _ => cases hp

def rwAtPath (ws : List Term) (lhs rhs : PTerm) : List PDir → PTerm → Option PTerm
  | [], p => if pEquiv ws 60 p lhs then some rhs else none
  | .dLam :: ds, .lam b => (rwAtPath ws lhs rhs ds b).map .lam
  | .dAppL :: ds, .app f a => (rwAtPath ws lhs rhs ds f).map (fun f' => .app f' a)
  | .dAppR :: ds, .app f a => (rwAtPath ws lhs rhs ds a).map (fun a' => .app f a')
  | .dWrap :: ds, .wrap wid a a2 b base => (rwAtPath ws lhs rhs ds base).map (.wrap wid a a2 b)
  | _ :: _, _ => none

theorem rwAtPath_sound {ws} (hw : WOk ws) {lhs rhs : PTerm} {n m xs}
    (hlr : ∀ d, Steps (lhs.eval ws d n m xs) (rhs.eval ws d n m xs)) :
    ∀ {path p q}, rwAtPath ws lhs rhs path p = some q →
      ∀ d, Steps (p.eval ws d n m xs) (q.eval ws d n m xs) := by
  intro path
  induction path with
  | nil =>
    intro p q h d; simp only [rwAtPath] at h
    split at h
    · rename_i hpe; cases h; rw [pEquiv_sound hw 60 hpe d n m xs]; exact hlr d
    · cases h
  | cons dir ds ih =>
    intro p q h d
    cases dir <;> cases p <;> simp only [rwAtPath, Option.map] at h <;> try cases h
    · rename_i b; cases hr : rwAtPath ws lhs rhs ds b with
      | none => rw [hr] at h; cases h
      | some b' => rw [hr] at h; cases h; exact (ih hr (d + 1)).context lam Beta.body
    · rename_i f a; cases hr : rwAtPath ws lhs rhs ds f with
      | none => rw [hr] at h; cases h
      | some f' => rw [hr] at h; cases h; exact (ih hr d).context (fun x => app x _) Beta.left
    · rename_i f a; cases hr : rwAtPath ws lhs rhs ds a with
      | none => rw [hr] at h; cases h
      | some a' => rw [hr] at h; cases h; exact (ih hr d).context (app _) Beta.right
    · rename_i wid a a2 b base; cases hr : rwAtPath ws lhs rhs ds base with
      | none => rw [hr] at h; cases h
      | some b' => rw [hr] at h; cases h; exact steps_wrapN (ih hr d)


end Limb.Theory.KrivineParamSteps
