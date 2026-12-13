import Verify
import Theory.Common

/-!
Church numerals and exponentiation under full beta-reduction without eta.
The positive-exponent precondition avoids identifying `λf. f` with Church numeral `1`.
-/
namespace Limb.Theory.Church
open Limb.Trap Limb.Trap.Term Limb.Verify Limb.Theory.Common

def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => app f (iter n f x)

def num (n : Nat) : Term := lam (lam (iter n (var 1) (var 0)))

theorem lift_iter (n d : Nat) (f x : Term) :
    lift d (iter n f x) = iter n (lift d f) (lift d x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iter, lift, ih, iter]

theorem subst_iter (n d : Nat) (a f x : Term) :
    subst d a (iter n f x) = iter n (subst d a f) (subst d a x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iter, subst, ih, iter]

theorem iter_add (m n : Nat) (f x : Term) :
    iter (m + n) f x = iter n f (iter m f x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, iter, ih, iter]

theorem apply_num (n : Nat) (f : Term) :
    Steps (app (num n) f) (lam (iter n (lift 0 f) (var 0))) := by
  apply Steps.next Beta.root
  rw [subst, subst_iter]
  exact .refl

/-- Each application of `λz. f^m z` appends `m` copies of `f`. -/
theorem blocks (m n : Nat) :
    Steps (iter n (lam (iter m (var 2) (var 0))) (var 0))
      (iter (m * n) (var 1) (var 0)) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact .refl
  | succ n ih =>
    rw [iter, Nat.mul_succ, iter_add]
    refine (ih.context (app _) Beta.right).trans ?_
    apply Steps.next Beta.root
    rw [subst_iter]
    exact .refl

theorem powers (m n : Nat) (hn : 0 < n) :
    Steps (iter n (num m) (var 0)) (lam (iter (m ^ n) (var 1) (var 0))) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.pow_one]
      exact apply_num m (var 0)
    | succ k =>
      rw [iter, Nat.pow_succ]
      refine ((ih (Nat.succ_pos k)).context (app (num m)) Beta.right).trans ?_
      refine (apply_num _ _).trans ?_
      rw [lift, lift_iter]
      exact (blocks (m ^ (k + 1)) m).context lam Beta.body

theorem exp (m n : Nat) (hn : 0 < n) :
    Steps (app (num n) (num m)) (num (m ^ n)) := by
  refine (apply_num _ _).trans ?_
  have eq : lift 0 (num m) = num m := by
    rw [num, lift, lift, lift_iter]
    rfl
  rw [eq]
  exact (powers m n hn).context lam Beta.body

theorem normal (n : Nat) : Normal (num n) := by
  have b : Normal (iter n (var 1) (var 0)) := by
    induction n with
    | zero => rintro ⟨_, s⟩; cases s
    | succ n ih =>
      rintro ⟨_, s⟩
      cases s with
      | left p => cases p
      | right p => exact ih ⟨_, p⟩
  rintro ⟨_, s⟩
  cases s with
  | body p => cases p with
    | body q => exact b ⟨_, q⟩

theorem pair {x y : Term} {a b : Nat} (p : Steps x (num a))
    (q : Steps y (num b)) (ha : 0 < a) :
    Steps (app x y) (num (b ^ a)) :=
  (p.context (fun t => app t y) Beta.left).trans
    ((q.context (app (num a)) Beta.right).trans (exp b a ha))

def Result (lid value : Nat) : Prop :=
  ∃ t, decode lid = some t ∧ Steps t (num value) ∧ Normal (num value)

theorem Result.hasNF (p : Result lid value) :
    ∃ t, decode lid = some t ∧ HasNormalForm t := by
  obtain ⟨t, h, s, nf⟩ := p
  exact ⟨t, h, _, s, nf⟩

theorem lid2844105 : Result 2844105 (3 ^ 27) := by
  refine ⟨app (lam (app (app (var 0) (var 0)) (var 0))) (num 3), rfl, ?_, normal _⟩
  apply Steps.next Beta.root
  exact pair (exp 3 3 (by decide)) (.refl (t := num 3)) (by decide)

theorem lid2844153 : Result 2844153 (27 ^ 3) := by
  refine ⟨app (lam (app (var 0) (app (var 0) (var 0)))) (num 3), rfl, ?_, normal _⟩
  apply Steps.next Beta.root
  exact pair (.refl (t := num 3)) (exp 3 3 (by decide)) (by decide)

theorem lid3201873 : Result 3201873 (2 ^ 16) := by
  let body := app (app (app (var 0) (var 0)) (var 0)) (var 0)
  refine ⟨app (lam body) (num 2), rfl, ?_, normal _⟩
  apply Steps.next Beta.root
  have two := Steps.refl (t := num 2)
  exact pair (pair (exp 2 2 (by decide)) two (by decide)) two (by decide)

theorem lid3202017 : Result 3202017 (2 ^ 16) := by
  let body := app (app (var 0) (app (var 0) (var 0))) (var 0)
  refine ⟨app (lam body) (num 2), rfl, ?_, normal _⟩
  apply Steps.next Beta.root
  have two := Steps.refl (t := num 2)
  exact pair (pair two (exp 2 2 (by decide)) (by decide)) two (by decide)

def F : Term := lam (app (var 0) (app (var 0) (num 2)))

theorem applyF (n : Nat) (hn : 0 < n) :
    Steps (app F (num n)) (num ((2 ^ n) ^ n)) := by
  apply Steps.next Beta.root
  exact pair (.refl (t := num n)) (exp 2 n hn) hn

theorem lid8315577 : Result 8315577 (2 ^ 256) := by
  refine ⟨app delta F, rfl, ?_, normal _⟩
  apply Steps.next Beta.root
  apply Steps.next Beta.root
  exact ((applyF 2 (by decide)).context (app F) Beta.right).trans (applyF 16 (by decide))

end Limb.Theory.Church
