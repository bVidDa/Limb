import Verify
import Theory.Schemes

/-!
Extension of `Limb.Trap` to finite mark intersections (`Marcas501`).
Each rule `(f, a, b)` requires every mark in `a : List Nat` to hold simultaneously
on the argument; bound occurrences receive the full mark list `a` and may select any
member. Empty `a` imposes no requirement on the argument.

Soundness (`noNormalForm`, `sound`, `verified`) uses only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.
-/
namespace Limb.Theory.Intersections
open Limb.Trap (Term Beta Steps Normal HasNormalForm Env initial lift subst bump bump_succ memo fetch memo_eq backwards)
open Limb.Trap.Term
open Limb.Verify (Path decode walk parsePath)
open Limb.Theory.Schemes (readLid)

abbrev Rule := Nat → List Nat → Nat → Prop

def push (Γ : Env) (v : List Nat) : Env
  | 0 => fun k => k ∈ v
  | i + 1 => Γ i

/-- An empty argument list requires no mark on `A`.
An abstraction must satisfy every transition of its mark `f`. -/
inductive Marked (R : Rule) : Env → Term → Nat → Prop where
  | ref : Γ i m → Marked R Γ (var i) m
  | ap : Marked R Γ F f → R f a b →
      (∀ m, m ∈ a → Marked R Γ A m) → Marked R Γ (app F A) b
  | abs : f ≠ 0 → (∀ a b, R f a b → Marked R (push Γ a) M b) →
      Marked R Γ (lam M) f

variable {R : Rule} {Γ Δ : Env}

def Embeds (Γ Δ : Env) (k : Nat) : Prop :=
  ∀ i m, Γ i m → Δ (bump k i) m

theorem Embeds.under (h : Embeds Γ Δ k) (v : List Nat) :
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

/-- Substitution preserves all marks held by the substituted binder. -/
structure Sub (R : Rule) (Γ Δ : Env) (k : Nat) (a : Term) : Prop where
  keep : ∀ i m, i < k → Γ i m → Δ i m
  hit : ∀ m, Γ k m → Marked R Δ a m
  down : ∀ i m, k < i → Γ i m → Δ (i - 1) m

theorem Sub.under (h : Sub R Γ Δ k a) (v : List Nat) :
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

theorem Sub.root (h : ∀ m, m ∈ v → Marked R Γ a m) : Sub R (push Γ v) Γ 0 a where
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
  zero : ∀ a b, R 0 a b → b = 0 ∨ 1 ∈ a
  one : R 1 [0] 1

def Ordinary (Γ : Env) := ∀ i m, Γ i m → m = 0

theorem Ordinary.under (h : Ordinary Γ) : Ordinary (push Γ [0]) := by
  intro i m hi
  cases i with
  | zero => exact List.mem_singleton.mp hi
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

abbrev Row := Nat × List Nat × Nat

def Present (rows : List Row) : Rule := fun f a b => (f, a, b) ∈ rows

def bind (σ : Nat → List Nat) (v : List Nat) : Nat → List Nat
  | 0 => v
  | i + 1 => σ i

def checkMark (rows : List Row) (t : Term) (σ : Nat → List Nat) (m : Nat) : Bool :=
  match t with
  | var i => (σ i).contains m
  | app F A =>
    let l := fun j => checkMark rows F σ j
    let r := fun j => checkMark rows A σ j
    let ml := memo l
    let mr := memo r
    rows.any fun (f, a, b) =>
      b == m && fetch l ml f && a.all (fun j => fetch r mr j)
  | lam M => m != 0 && rows.all fun (f, a, b) =>
      f != m || checkMark rows M (bind σ a) b

def check (rows : List Row) (t : Term) : Bool :=
  rows.contains (1, [0], 1) &&
  rows.all (fun (f, a, b) => f != 0 || b == 0 || a.contains 1) &&
  checkMark rows t (fun _ => [0]) 1

theorem checkMark_sound (h : checkMark rows t σ m = true)
    (env : ∀ i j, j ∈ σ i → Γ i j) : Marked (Present rows) Γ t m := by
  induction t generalizing σ m Γ with
  | var i =>
    rw [checkMark] at h
    exact .ref (env _ _ (List.mem_of_elem_eq_true h))
  | app F A il ir =>
    rw [checkMark, memo_eq, memo_eq, List.any_eq_true] at h
    obtain ⟨⟨f, a, b⟩, mem, ok⟩ := h
    obtain ⟨left, ha⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eq, hf⟩ := Bool.and_eq_true_iff.mp left
    have same : b = m := eq_of_beq eq
    subst b
    apply Marked.ap (il hf env) mem
    intro j e
    exact ir (List.all_eq_true.mp ha j e) env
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
    exact List.mem_singleton.mp e

def verify (n : Nat) (rs : List Row) (paths : List Path) : Bool :=
  match readLid n with
  | none => false
  | some t =>
    match walk t paths with
    | none => false
    | some ⟨u, _⟩ => check rs u

theorem verified {n rs paths} (h : verify n rs paths = true) :
    ∃ t, readLid n = some t ∧ ¬ HasNormalForm t := by
  unfold verify at h
  cases e : readLid n with
  | none => rw [e] at h; contradiction
  | some t =>
    rw [e] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨u, s⟩ := pair
      simp only [w] at h
      exact ⟨t, rfl, backwards s (sound h)⟩

def parseSteps (s : String) : Option (List Path) :=
  if s == "-" then some [] else (s.splitOn ",").mapM parsePath

def parseRow (s : String) : Option Row := do
  let [f, a, b] := s.splitOn ":" | none
  let inputs ← if a == "-" then some [] else (a.splitOn ",").mapM String.toNat?
  return (← f.toNat?, inputs, ← b.toNat?)

/-- Verify a certificate line `I <lid> <pre|-> <f:args:b> ...`. -/
def checkLine (line : String) : Option {n : Nat // ∃ t, readLid n = some t ∧ ¬ HasNormalForm t} := do
  let "I" :: ns :: pre :: rowTokens := line.trimAscii.toString.splitOn " " | none
  guard (!rowTokens.isEmpty)
  let n ← ns.toNat?
  let paths ← parseSteps pre
  let rs ← rowTokens.mapM parseRow
  if h : verify n rs paths = true then
    return ⟨n, verified h⟩
  else none

#guard (checkLine "I 441 - 1:0:1 0:-:0 0:1:1 0:1:2 2:2:1").isSome
#guard (checkLine "I 21185 - 1:0:1 0:-:0 0:1:1 0:1:2 2:2:1").isNone
#guard (checkLine "I 441 - 0:0:1 1:0:1").isNone

def audit (stream : IO.FS.Stream) (expected : Nat) : IO Unit := do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    count := count + 1
    let some ⟨lid, _⟩ := checkLine line
      | throw (IO.userError s!"Intersection certificate rejected at line {count}")
    if seen.contains lid then
      throw (IO.userError s!"Duplicate intersection LID {lid} at line {count}")
    unless count ≤ expected do
      throw (IO.userError s!"Intersection count exceeded {expected} at line {count}")
    seen := seen.insert lid ()
  unless count == expected do
    throw (IO.userError s!"Expected {expected} intersection certs, read {count}")
  IO.println s!"Verified {count} intersection-mark divergences"

end Limb.Theory.Intersections
