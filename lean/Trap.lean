/-!
Formal non-termination kernel for full untyped beta-reduction via safe marking tables.
Zero Mathlib dependencies; compiles directly with Lean 4.36.0 (`lean lean/Trap.lean`).
De Bruijn indices are 0-based from the nearest enclosing lambda.
-/
namespace Limb.Trap

inductive Term where
  | var (i : Nat)
  | lam (body : Term)
  | app (f a : Term)

open Term

def lift (cut : Nat) : Term → Term
  | var i => var (if i < cut then i else i + 1)
  | lam b => lam (lift (cut + 1) b)
  | app f a => app (lift cut f) (lift cut a)

/-- Substitute `u` for De Bruijn index `k` and drop its binder. -/
def subst (k : Nat) (u : Term) : Term → Term
  | var i => if i < k then var i else if i = k then u else var (i - 1)
  | lam b => lam (subst (k + 1) (lift 0 u) b)
  | app f a => app (subst k u f) (subst k u a)

inductive Beta : Term → Term → Prop where
  | root : Beta (app (lam b) a) (subst 0 a b)
  | body : Beta b b' → Beta (lam b) (lam b')
  | left : Beta f f' → Beta (app f a) (app f' a)
  | right : Beta a a' → Beta (app f a) (app f a')

inductive Steps : Term → Term → Prop where
  | refl : Steps t t
  | next : Beta t u → Steps u v → Steps t v

def Normal (t : Term) : Prop := ¬ ∃ u, Beta t u
def HasNormalForm (t : Term) : Prop := ∃ u, Steps t u ∧ Normal u

abbrev Env := Nat → Nat → Prop
abbrev Rule := Nat → Option Nat → Nat → Prop

def initial : Env := fun _ k => k = 0

def push (Γ : Env) (v : Option Nat) : Env
  | 0 => fun k => v = some k
  | i + 1 => Γ i

/-- A `none` argument mark imposes no requirement on `A`.
An abstraction must satisfy every transition of its mark `f`. -/
inductive Marked (R : Rule) : Env → Term → Nat → Prop where
  | ref : Γ i m → Marked R Γ (var i) m
  | ap : Marked R Γ F f → R f a b →
      (∀ m, a = some m → Marked R Γ A m) → Marked R Γ (app F A) b
  | abs : f ≠ 0 → (∀ a b, R f a b → Marked R (push Γ a) M b) →
      Marked R Γ (lam M) f

variable {R : Rule} {Γ Δ : Env}

def bump (k i : Nat) := if i < k then i else i + 1

theorem bump_succ (k i : Nat) : bump (k + 1) (i + 1) = bump k i + 1 := by
  unfold bump
  by_cases h : i < k
  · rw [ite_eq_left (Nat.succ_lt_succ h), ite_eq_left h]
  · rw [ite_eq_right (mt Nat.lt_of_succ_lt_succ h), ite_eq_right h]

def Embeds (Γ Δ : Env) (k : Nat) : Prop :=
  ∀ i m, Γ i m → Δ (bump k i) m

theorem Embeds.under (h : Embeds Γ Δ k) (v : Option Nat) :
    Embeds (push Γ v) (push Δ v) (k + 1) := by
  intro i m
  cases i with
  | zero =>
    unfold bump
    rw [ite_eq_left (Nat.zero_lt_succ k)]
    exact id
  | succ i => rw [bump_succ]; exact h i m

theorem Marked.weaken (h : Marked R Γ t b) (e : Embeds Γ Δ k) :
    Marked R Δ (lift k t) b := by
  induction h generalizing Δ k with
  | ref hi => exact .ref (e _ _ hi)
  | ap _ r _ il ir => exact .ap (il e) r (fun m h => ir m h e)
  | abs nz _ ih => exact .abs nz (fun a b r => ih a b r (e.under a))

structure Sub (R : Rule) (Γ Δ : Env) (k : Nat) (a : Term) : Prop where
  keep : ∀ i m, i < k → Γ i m → Δ i m
  hit : ∀ m, Γ k m → Marked R Δ a m
  down : ∀ i m, k < i → Γ i m → Δ (i - 1) m

theorem Sub.under (h : Sub R Γ Δ k a) (v : Option Nat) :
    Sub R (push Γ v) (push Δ v) (k + 1) (lift 0 a) where
  keep := by
    intro i m hi
    cases i with
    | zero => exact id
    | succ i => exact h.keep i m (Nat.lt_of_succ_lt_succ hi)
  hit := by
    intro m hi
    apply (h.hit m hi).weaken
    intro i j
    unfold bump
    rw [ite_eq_right (Nat.not_lt_zero i)]
    exact id
  down := by
    intro i m hi
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ i =>
      have lt := Nat.lt_of_succ_lt_succ hi
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ j => exact h.down (j + 1) m lt

theorem Marked.substitute (h : Marked R Γ t b) (s : Sub R Γ Δ k a) :
    Marked R Δ (subst k a t) b := by
  induction h generalizing Δ k a with
  | @ref _ i _ hi =>
    rw [subst]
    rcases Nat.lt_trichotomy i k with lt | eq | gt
    · rw [ite_eq_left lt]
      exact .ref (s.keep _ _ lt hi)
    · rw [eq, ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]
      rw [eq] at hi
      exact s.hit _ hi
    · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)), ite_eq_right (Ne.symm (Nat.ne_of_lt gt))]
      exact .ref (s.down _ _ gt hi)
  | ap _ r _ il ir => exact .ap (il s) r (fun m h => ir m h s)
  | abs nz _ ih => exact .abs nz (fun v b r => ih v b r (s.under v))

theorem Sub.root (h : ∀ m, v = some m → Marked R Γ a m) : Sub R (push Γ v) Γ 0 a where
  keep := by intro i m hi; contradiction
  hit := h
  down := by
    intro i m hi
    cases i with
    | zero => contradiction
    | succ i => exact id

theorem Marked.preserve (h : Marked R Γ t b) (s : Beta t u) : Marked R Γ u b := by
  induction h generalizing u with
  | ref _ => cases s
  | ap hf r ha il ir =>
    cases s with
    | root =>
      cases hf with
      | abs _ body => exact (body _ _ r).substitute (Sub.root ha)
    | left p => exact .ap (il p) r ha
    | right p => exact .ap hf r (fun m eq => ir m eq p)
  | abs nz _ ih =>
    cases s with
    | body p => exact .abs nz (fun a b r => ih a b r p)

theorem Marked.closed (h : Marked R Γ t b) (steps : Steps t u) : Marked R Γ u b := by
  induction steps with
  | refl => exact h
  | next s _ ih => exact ih (h.preserve s)

structure Safe (R : Rule) : Prop where
  zero : ∀ a b, R 0 a b → b = 0 ∨ a = some 1
  one : R 1 (some 0) 1

def Ordinary (Γ : Env) := ∀ i m, Γ i m → m = 0

theorem Ordinary.under (h : Ordinary Γ) : Ordinary (push Γ (some 0)) := by
  intro i m hi
  cases i with
  | zero => exact (Option.some.inj hi).symm
  | succ i => exact h i m hi

/-- In normal form, any non-zero mark must describe an abstraction and can never be `1`. -/
theorem Marked.normal (h : Marked R Γ t b) (safe : Safe R) (env : Ordinary Γ)
    (nf : Normal t) : b = 0 ∨ ((∃ M, t = lam M) ∧ b ≠ 1) := by
  induction h with
  | ref hi => exact .inl (env _ _ hi)
  | ap _ r _ il ir =>
    have fn := il env (by rintro ⟨_, p⟩; exact nf ⟨_, .left p⟩)
    rcases fn with eq | ⟨⟨M, eq⟩, _⟩
    · rw [eq] at r
      rcases safe.zero _ _ r with z | one
      · exact .inl z
      have arg := ir 1 one env (by rintro ⟨_, p⟩; exact nf ⟨_, .right p⟩)
      rcases arg with bad | ⟨_, bad⟩
      · contradiction
      · exact False.elim (bad rfl)
    · rw [eq] at nf
      exact False.elim (nf ⟨_, .root⟩)
  | abs _ _ ih =>
    refine .inr ⟨⟨_, rfl⟩, ?_⟩
    intro eq
    rw [eq] at ih
    have body := ih _ _ safe.one env.under (by rintro ⟨_, p⟩; exact nf ⟨_, .body p⟩)
    rcases body with bad | ⟨_, bad⟩
    · contradiction
    · exact bad rfl

theorem noNormalForm (safe : Safe R) (h : Marked R initial t 1) : ¬ HasNormalForm t := by
  rintro ⟨u, steps, normal⟩
  rcases (h.closed steps).normal safe (fun _ _ h => h) normal with bad | ⟨_, bad⟩
  · contradiction
  · exact bad rfl

abbrev Row := Nat × Option Nat × Nat

def Present (rows : List Row) : Rule := fun f a b => (f, a, b) ∈ rows

def bind (σ : Nat → Option Nat) (v : Option Nat) : Nat → Option Nat
  | 0 => v
  | i + 1 => σ i

def memo (f : Nat → Bool) : List (Thunk Bool) :=
  (List.range 12).map fun k => Thunk.mk fun _ => f k

def fetch (f : Nat → Bool) (cache : List (Thunk Bool)) (m : Nat) : Bool :=
  match cache[m]? with
  | some x => x.get
  | none => f m

theorem memo_eq (f : Nat → Bool) : fetch f (memo f) = f := by
  funext m
  unfold fetch memo
  by_cases h : m < 12
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_map, List.getElem_range]
    rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]

def checkMark (rows : List Row) (t : Term) (σ : Nat → Option Nat) (m : Nat) : Bool :=
  match t with
  | var i => σ i == some m
  | app F A =>
    let l := fun j => checkMark rows F σ j
    let r := fun j => checkMark rows A σ j
    let ml := memo l
    let mr := memo r
    rows.any fun (f, a, b) =>
      b == m && fetch l ml f &&
        match a with
        | none => true
        | some j => fetch r mr j
  | lam M => m != 0 && rows.all fun (f, a, b) =>
      f != m || checkMark rows M (bind σ a) b

def check (rows : List Row) (t : Term) : Bool :=
  rows.contains (1, some 0, 1) &&
  rows.all (fun (f, a, b) => f != 0 || b == 0 || a == some 1) &&
  checkMark rows t (fun _ => some 0) 1

theorem checkMark_sound (h : checkMark rows t σ m = true)
    (env : ∀ i j, σ i = some j → Γ i j) : Marked (Present rows) Γ t m := by
  induction t generalizing σ m Γ with
  | var i =>
    rw [checkMark] at h
    exact .ref (env _ _ (eq_of_beq h))
  | app F A il ir =>
    rw [checkMark, memo_eq, memo_eq, List.any_eq_true] at h
    obtain ⟨⟨f, a, b⟩, mem, ok⟩ := h
    obtain ⟨left, ha⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eq, hf⟩ := Bool.and_eq_true_iff.mp left
    have same : b = m := eq_of_beq eq
    subst b
    apply Marked.ap (il hf env) mem
    intro j e
    subst a
    exact ir ha env
  | lam M ih =>
    rw [checkMark, Bool.and_eq_true_iff, List.all_eq_true] at h
    obtain ⟨nz, all⟩ := h
    apply Marked.abs (by simpa using nz)
    intro a b r
    have body := all (m, a, b) r
    simp only [bne_self_eq_false, Bool.false_or] at body
    apply ih body
    intro i j e
    cases i with
    | zero => exact e
    | succ i => exact env i j e

theorem sound {rows : List Row} {t : Term} (h : check rows t = true) :
    ¬ HasNormalForm t := by
  rw [check, Bool.and_eq_true_iff, Bool.and_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨one, zero⟩, ok⟩ := h
  apply noNormalForm (R := Present rows)
  · constructor
    · intro a b mem
      have z := zero (0, a, b) mem
      simpa using z
    · exact List.mem_of_elem_eq_true one
  · apply checkMark_sound ok
    intro i j e
    exact (Option.some.inj e).symm

end Limb.Trap
