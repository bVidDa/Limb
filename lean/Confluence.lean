import Trap

/-!
Church-Rosser confluence via Tait-Martin-Lof parallel reduction and complete developments (`dev`).
Proves backwards preservation of non-termination and completeness of iterated developments.
-/
namespace Limb.Trap
open Term

theorem app_eq (hf : F = G) (ha : A = B) : app F A = app G B := by rw [hf, ha]

theorem lift_lift (t : Term) (h : i ≤ j) :
    lift i (lift j t) = lift (j + 1) (lift i t) := by
  induction t generalizing i j with
  | var k =>
    simp only [lift]
    congr 1
    repeat' first | omega | split
  | lam b ih => exact congrArg lam (ih (Nat.succ_le_succ h))
  | app f a il ir => exact app_eq (il h) (ir h)

theorem sub_lift (t a : Term) (k : Nat) : subst k a (lift k t) = t := by
  induction t generalizing a k with
  | var i =>
    simp only [lift, subst]
    repeat' first | rfl | omega | split
  | lam b ih => exact congrArg lam (ih _ _)
  | app f a il ir => exact app_eq (il _ _) (ir _ _)

theorem lift_sub_hi (t a : Term) (h : i ≤ j) :
    lift j (subst i a t) = subst i (lift j a) (lift (j + 1) t) := by
  induction t generalizing a i j with
  | var k =>
    simp only [subst, lift]
    split
    · simp only [lift]; split <;> split <;> first | rfl | omega
    split
    · subst k
      simp [Nat.lt_succ_of_le h]
    · simp only [lift]
      repeat' first | rfl | omega | split | (congr 1 <;> omega)
  | lam b ih =>
    simp only [lift, subst, ih _ (Nat.succ_le_succ h), lift_lift a (Nat.zero_le j)]
  | app f a il ir => exact app_eq (il _ h) (ir _ h)

theorem lift_sub_lo (t a : Term) (h : i ≤ j) :
    lift i (subst j a t) = subst (j + 1) (lift i a) (lift i t) := by
  induction t generalizing a i j with
  | var k =>
    simp only [subst, lift]
    split
    · simp only [lift]; split <;> split <;> first | rfl | omega
    split
    · subst k
      simp [Nat.not_lt_of_ge h]
    · simp only [lift]
      repeat' first | rfl | omega | split | (congr 1 <;> omega)
  | lam b ih =>
    simp only [lift, subst, ih _ (Nat.succ_le_succ h), lift_lift a (Nat.zero_le i)]
  | app f a il ir => exact app_eq (il _ h) (ir _ h)

theorem sub_sub (t a b : Term) (h : i ≤ j) :
    subst j a (subst i b t) = subst i (subst j a b) (subst (j + 1) (lift i a) t) := by
  induction t generalizing a b i j with
  | var k =>
    rcases Nat.lt_trichotomy k i with lt | eq | gt
    · simp [subst, lt, show k < j + 1 by omega, show k < j by omega]
    · subst k; simp [subst, Nat.lt_succ_of_le h]
    · rcases Nat.lt_trichotomy k (j + 1) with l | e | g
      · simp [subst, l, show ¬ k < i by omega, show k ≠ i by omega, show k - 1 < j by omega]
      · subst k
        simp [subst, show ¬ j + 1 < i by omega, show j + 1 ≠ i by omega, sub_lift]
      · simp [subst, show ¬ k < i by omega, show k ≠ i by omega, show ¬ k < j + 1 by omega,
          show k ≠ j + 1 by omega, show ¬ k - 1 < j by omega, show k - 1 ≠ j by omega,
          show ¬ k - 1 < i by omega, show k - 1 ≠ i by omega]
  | lam t ih =>
    simp only [subst, ih _ _ (Nat.succ_le_succ h), lift_sub_lo b a (Nat.zero_le j),
      lift_lift a (Nat.zero_le i)]
  | app f a il ir => exact app_eq (il _ _ h) (ir _ _ h)

inductive Par : Term → Term → Prop where
  | ref : Par (var i) (var i)
  | abs : Par b b' → Par (lam b) (lam b')
  | ap : Par f f' → Par a a' → Par (app f a) (app f' a')
  | root : Par b b' → Par a a' → Par (app (lam b) a) (subst 0 a' b')

theorem Par.refl (t : Term) : Par t t := by
  induction t with
  | var _ => exact .ref
  | lam _ ih => exact .abs ih
  | app _ _ il ir => exact .ap il ir

theorem Par.weaken (p : Par t u) (k : Nat) : Par (lift k t) (lift k u) := by
  induction p generalizing k with
  | ref => exact .ref
  | abs _ ih => exact .abs (ih _)
  | ap _ _ il ir => exact .ap (il _) (ir _)
  | root _ _ il ir =>
    rw [lift_sub_hi _ _ (Nat.zero_le k)]
    exact .root (il _) (ir _)

theorem Par.sub (p : Par t u) (q : Par a b) (k : Nat) :
    Par (subst k a t) (subst k b u) := by
  induction p generalizing k a b with
  | ref =>
    simp only [subst]
    split
    · exact .ref
    split
    · exact q
    · exact .ref
  | abs _ ih => exact .abs (ih (q.weaken 0) _)
  | ap _ _ il ir => exact .ap (il q _) (ir q _)
  | root _ _ il ir =>
    rw [sub_sub _ _ _ (Nat.zero_le k)]
    exact .root (il (q.weaken 0) _) (ir q _)

def dev : Term → Term
  | var i => var i
  | lam b => lam (dev b)
  | app (lam b) a => subst 0 (dev a) (dev b)
  | app f a => app (dev f) (dev a)

theorem Par.triangle (p : Par t u) : Par u (dev t) := by
  induction p with
  | ref => exact .ref
  | abs _ ih => exact .abs ih
  | @ap f _ _ _ p _ il ir =>
    cases f with
    | var _ => exact .ap il ir
    | app _ _ => exact .ap il ir
    | lam b =>
      cases p
      rw [dev] at il
      cases il with
      | abs h => exact .root h ir
  | root _ _ il ir => exact il.sub ir 0

theorem Beta.par (s : Beta t u) : Par t u := by
  induction s with
  | root => exact .root (.refl _) (.refl _)
  | body _ ih => exact .abs ih
  | left _ ih => exact .ap ih (.refl _)
  | right _ ih => exact .ap (.refl _) ih

theorem Steps.trans (p : Steps t u) (q : Steps u v) : Steps t v := by
  induction p with
  | refl => exact q
  | next s _ ih => exact .next s (ih q)

theorem Steps.context (p : Steps t u) (C : Term → Term)
    (h : ∀ {x y}, Beta x y → Beta (C x) (C y)) : Steps (C t) (C u) := by
  induction p with
  | refl => exact .refl
  | next s _ ih => exact .next (h s) ih

theorem Par.steps (p : Par t u) : Steps t u := by
  induction p with
  | ref => exact .refl
  | abs _ ih => exact ih.context lam Beta.body
  | ap _ _ il ir =>
    exact (il.context (fun x => app x _) Beta.left).trans (ir.context (app _) Beta.right)
  | root _ _ il ir =>
    have l := il.context lam Beta.body
    apply (l.context (fun x => app x _) Beta.left).trans
    apply (ir.context (app _) Beta.right).trans
    exact .next .root .refl

theorem strip (p : Steps t u) (q : Par t v) : ∃ w, Par u w ∧ Steps v w := by
  induction p generalizing v with
  | refl => exact ⟨_, q, .refl⟩
  | next s _ ih =>
    obtain ⟨w, a, b⟩ := ih s.par.triangle
    exact ⟨w, a, q.triangle.steps.trans b⟩

theorem confluence (p : Steps t u) (q : Steps t v) : ∃ w, Steps u w ∧ Steps v w := by
  induction p generalizing v with
  | refl => exact ⟨_, q, .refl⟩
  | next s _ ih =>
    obtain ⟨_, a, b⟩ := strip q s.par
    obtain ⟨w, c, d⟩ := ih b
    exact ⟨w, c, a.steps.trans d⟩

theorem backwards (h : Steps t u) (bad : ¬ HasNormalForm u) : ¬ HasNormalForm t := by
  rintro ⟨v, p, nf⟩
  obtain ⟨w, left, right⟩ := confluence h p
  cases right with
  | refl => exact bad ⟨_, left, nf⟩
  | next s _ => exact nf ⟨_, s⟩

def iterDev : Nat → Term → Term
  | 0, t => t
  | n + 1, t => iterDev n (dev t)

theorem Par.iter (p : Par t u) (n : Nat) : Par (iterDev n t) (iterDev n u) := by
  induction n generalizing t u with
  | zero => exact p
  | succ _ ih => exact ih p.triangle.triangle

theorem cofinal (p : Steps t u) : ∃ n, Steps u (iterDev n t) := by
  induction p with
  | refl => exact ⟨0, .refl⟩
  | next s _ ih =>
    obtain ⟨n, q⟩ := ih
    exact ⟨n + 1, q.trans (s.par.triangle.iter n).steps⟩

theorem complete (h : HasNormalForm t) : ∃ n, Normal (iterDev n t) := by
  obtain ⟨v, p, nf⟩ := h
  obtain ⟨n, q⟩ := cofinal p
  refine ⟨n, ?_⟩
  have eq : ∀ {x y}, Steps x y → Normal x → x = y := by
    intro x y st normal
    cases st with
    | refl => rfl
    | next s _ => exact False.elim (normal ⟨_, s⟩)
  rw [← eq q nf]
  exact nf

theorem devSteps (t : Term) : Steps t (dev t) := (Par.refl t).triangle.steps

theorem iterDevSteps (n : Nat) (t : Term) : Steps t (iterDev n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ _ ih => exact (devSteps t).trans (ih _)

theorem fixed (h : dev t = t) (bad : ¬ Normal t) : ¬ HasNormalForm t := by
  intro nf
  obtain ⟨n, ok⟩ := complete nf
  have eq : iterDev n t = t := by
    clear ok
    induction n with
    | zero => rfl
    | succ n ih => rw [iterDev, h, ih]
  rw [eq] at ok
  exact bad ok

end Limb.Trap
