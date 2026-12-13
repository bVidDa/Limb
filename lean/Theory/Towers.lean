import Theory.Church

/-!
Verification of Church-numeral application towers without evaluating the final
exponentiation. Unused outer lambda binders (`wrap k`) are permitted.
-/
namespace Limb.Theory.Towers
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Church

inductive Expr where
  | num : Nat → Expr
  | ap : Expr → Expr → Expr

def term : Expr → Term
  | .num k => Church.num (k + 1)
  | .ap x y => app (term x) (term y)

def value : Expr → Nat
  | .num k => k + 1
  | .ap x y => value y ^ value x

theorem positive (e : Expr) : 0 < value e := by
  induction e with
  | num => exact Nat.succ_pos _
  | ap _ _ _ ih => exact Nat.pow_pos ih

theorem reduce (e : Expr) : Steps (term e) (Church.num (value e)) := by
  induction e with
  | num => exact .refl
  | ap x y ih jh => exact Church.pair ih jh (positive x)

def power : Expr → Nat × Nat
  | .num 3 => (2, 2)
  | .num k => (k + 1, 1)
  | .ap x y => ((power y).1, (power y).2 * value x)

theorem power_eq (e : Expr) : value e = (power e).1 ^ (power e).2 := by
  induction e with
  | num k =>
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k + 4 => simp [value, power]
  | ap x y _ ih =>
    simp only [value, power]
    rw [ih, Nat.pow_mul]

theorem under (k : Nat) (s : Steps t u) : Steps (wrap k t) (wrap k u) := by
  induction k with
  | zero => exact s
  | succ k ih => exact ih.context lam Beta.body

theorem nf (k : Nat) (h : Normal t) : Normal (wrap k t) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rintro ⟨_, s⟩
    cases s with
    | body p => exact ih ⟨_, p⟩

def accept (n k b a : Nat) (e : Expr) (paths : List Path) : Bool :=
  match decode n with
  | none => false
  | some t => match walk t paths with
    | none => false
    | some ⟨u, _⟩ => decide (power e = (b, a)) && decide (u = wrap k (term e))

theorem sound (h : accept n k b a e paths = true) :
    ∃ t, decode n = some t ∧ Steps t (wrap k (Church.num (b ^ a))) ∧
        Normal (wrap k (Church.num (b ^ a))) := by
  unfold accept at h
  cases d : decode n with
  | none => rw [d] at h; contradiction
  | some t =>
    rw [d] at h
    cases w : walk t paths with
    | none => simp [w] at h
    | some p =>
      obtain ⟨u, s⟩ := p
      simp only [w, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨t, rfl, s.trans ?_, nf k (Church.normal _)⟩
      have eq := power_eq e
      rw [h.1] at eq
      rw [h.2, ← show value e = b ^ a from eq]
      exact under k (reduce e)

def parse (xs : List String) : Option Expr := do
  let mut st : List Expr := []
  for x in xs do
    if x == "*" then
      let y :: z :: rest := st | none
      st := .ap z y :: rest
    else
      let some (k + 1) := x.toNat? | none
      st := .num k :: st
  let [e] := st | none
  return e

end Limb.Theory.Towers
