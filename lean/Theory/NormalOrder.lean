import Theory.BetaLength
import Theory.Families

/-!
`NormalOrder.lean` — Church–Klop λI Normal-Order Length Lower-Bound Theorem.

Proves that in the non-erasing `λI` fragment (`isLambdaI t = true`), strong normal-order
reduction (`Limb.Theory.Families.run`) is length-maximal among all β-reduction paths:
if `t` admits any `k`-step β-sequence (`Long t k`), then `run k t` succeeds (`∃ u, run k t = some u`).

Adapted cleanly from Codex 1's `NormalOrder.lean` directly on top of `Limb.Theory.BetaLength`
and `Limb.Theory.Families`, with zero `sorry`/`axiom`/`partial`.
-/
namespace Limb.Theory.NormalOrder
open Limb.Trap Limb.Trap.Term Limb.Theory.LambdaI Limb.Theory.Families Limb.Theory.BetaLength

/-- Strong normal-order single-step function (value projection of `Families.firstStep`). -/
def lo (t : Term) : Option Term := (Limb.Theory.Families.firstStep t).map Subtype.val

/-- Predicate asserting `t` is not a λ-abstraction. -/
def Outside (t : Term) : Prop := ∀ b, t ≠ lam b

theorem loRoot : lo (app (lam b) a) = some (subst 0 a b) := rfl

theorem loLam : lo (lam b) = (lo b).map lam := by
  unfold lo
  rw [Limb.Theory.Families.firstStep]
  cases Limb.Theory.Families.firstStep b <;> rfl

theorem loApp (nf : Outside f) :
    lo (app f a) = match lo f with
    | some g => some (app g a)
    | none => (lo a).map (app f) := by
  unfold lo
  rw [Limb.Theory.Families.firstStep]
  case x => exact nf
  cases f with
  | lam b => exact False.elim (nf b rfl)
  | var i =>
    cases Limb.Theory.Families.firstStep (var i) <;>
    cases Limb.Theory.Families.firstStep a <;> rfl
  | app f g =>
    cases Limb.Theory.Families.firstStep (app f g) <;>
    cases Limb.Theory.Families.firstStep a <;> rfl

theorem enabled (p : Beta t v) : ∃ u, lo t = some u := by
  induction p with
  | root => exact ⟨_, rfl⟩
  | body _ ih =>
    obtain ⟨_, h⟩ := ih
    rw [loLam, h]
    exact ⟨_, rfl⟩
  | @left f f' a _ ih =>
    by_cases e : ∃ b, f = lam b
    · obtain ⟨_, rfl⟩ := e; exact ⟨_, rfl⟩
    rw [loApp (fun b h => e ⟨b, h⟩)]
    obtain ⟨_, h⟩ := ih
    rw [h]; exact ⟨_, rfl⟩
  | @right a a' f _ ih =>
    by_cases e : ∃ b, f = lam b
    · obtain ⟨_, rfl⟩ := e; exact ⟨_, rfl⟩
    rw [loApp (fun b h => e ⟨b, h⟩)]
    obtain ⟨_, h⟩ := ih
    cases lo f <;> simp [h]

theorem certified (h : lo t = some u) : Beta t u := by
  unfold lo at h
  cases s : Limb.Theory.Families.firstStep t with
  | none => simp [s] at h
  | some z =>
    have eq : z.val = u := by simpa [s] using h
    exact eq ▸ z.property

theorem stillOutside (nf : Outside f) (p : Beta f f') (l : lo f = some g) (e : f' ≠ g) :
    Outside f' := by
  intro z hz
  cases p with
  | root => exact e (Option.some.inj (loRoot.symm.trans l))
  | body => exact nf _ rfl
  | left => cases hz
  | right => cases hz

/-- Diamond-with-residual square for `λI`: contracting any redex other than the normal-order
redex leaves the normal-order redex intact, with at least one residual (`Plus`) by non-erasure. -/
theorem square (h : isLambdaI t = true) (l : lo t = some u) (b : Beta t v) :
    v = u ∨ ∃ w, lo v = some w ∧ Plus u w := by
  induction t generalizing u v with
  | var => cases b
  | lam z ih =>
    simp only [isLambdaI, Bool.and_eq_true] at h
    rw [loLam] at l
    cases q : lo z with
    | none => simp [q] at l
    | some y =>
      simp [q] at l
      subst u
      cases b with
      | body p =>
        rcases ih h.2 q p with rfl | ⟨w, hw, g⟩
        · exact .inl rfl
        · exact .inr ⟨_, by rw [loLam, hw]; rfl, g.context lam (fun e => .body e)⟩
  | app f a ihf iha =>
    simp only [isLambdaI, Bool.and_eq_true] at h
    by_cases top : ∃ z, f = lam z
    · obtain ⟨z, rfl⟩ := top
      rw [loRoot] at l
      cases l
      cases b with
      | root => exact .inl rfl
      | left p =>
        cases p with
        | body q => exact .inr ⟨_, loRoot, .single (beta_subst_body q _ _)⟩
      | right q =>
        have uses : 0 < Limb.Height.uses 0 z := by
          have g := h.1
          simp [isLambdaI] at g
          exact g.1
        exact .inr ⟨_, loRoot, Plus.subst_arg q 0 z uses⟩
    have nf : Outside f := fun z e => top ⟨z, e⟩
    rw [loApp nf] at l
    cases q : lo f with
    | some g =>
      simp [q] at l
      subst u
      cases b with
      | root => exact False.elim (nf _ rfl)
      | @left _ f' _ p =>
        by_cases eq : f' = g
        · exact .inl (by rw [eq])
        rcases ihf h.1 q p with e | ⟨w, hw, g'⟩
        · exact .inl (by rw [e])
        · have nf' := stillOutside nf p q eq
          exact .inr ⟨_, by rw [loApp nf', hw], g'.context (fun t => app t a) (fun e => .left e)⟩
      | right p => exact .inr ⟨_, by rw [loApp nf, q], .single (.right p)⟩
    | none =>
      cases r : lo a with
      | none => simp [q, r] at l
      | some j =>
        simp [q, r] at l
        subst u
        cases b with
        | root => exact False.elim (nf _ rfl)
        | left p =>
          obtain ⟨_, g⟩ := enabled p
          simp [q] at g
        | right p =>
          rcases iha h.2 r p with e | ⟨w, hw, g⟩
          · exact .inl (by rw [e])
          · exact .inr ⟨_, by rw [loApp nf, q, hw]; rfl, g.context (app f) (fun e => .right e)⟩

theorem plusLong (q : Plus t u) (l : Long u k) : Long t (k + 1) := by
  cases q with
  | single b =>
    obtain ⟨_, g⟩ := l
    exact ⟨_, .cons b g⟩
  | step b r =>
    obtain ⟨_, g⟩ := backSteps r.steps l
    exact ⟨_, .cons b g⟩

theorem maximalStep (k : Nat) (ht : isLambdaI t = true)
    (step : lo t = some u) (h : Long t (k + 1)) : Long u k := by
  induction k generalizing t u with
  | zero => exact ⟨_, .nil⟩
  | succ k ih =>
    obtain ⟨_, s⟩ := h
    cases s with
    | cons p g =>
      rcases square ht step p with eq | ⟨w, l, z⟩
      · subst u; exact ⟨_, g⟩
      exact plusLong z (ih (isLambdaI_beta ht p) l ⟨_, g⟩)

/-- Main Church–Klop normal-order length lower bound for `λI`: any `k`-step β-sequence from
a `λI` term `t` guarantees strong normal-order reduction `Families.run k t` succeeds. -/
theorem maximal (k : Nat) (ht : isLambdaI t = true) (h : Long t k) :
    ∃ u, Limb.Theory.Families.run k t = some u := by
  induction k generalizing t with
  | zero => exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨_, z⟩ := h
    cases z with
    | cons b g =>
      obtain ⟨u, s⟩ := enabled b
      obtain ⟨w, q⟩ := ih (isLambdaI_beta ht (certified s)) (maximalStep k ht s ⟨_, .cons b g⟩)
      refine ⟨w, ?_⟩
      rw [Limb.Theory.Families.run]
      unfold lo at s
      cases e : Limb.Theory.Families.firstStep t with
      | none => simp [e] at s
      | some v =>
        have eq : v.val = u := by simpa [e] using s
        change Limb.Theory.Families.run k v.val = some w
        exact eq.symm ▸ q

end Limb.Theory.NormalOrder
