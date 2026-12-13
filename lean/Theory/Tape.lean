import Trap

/-!
Preorder tape encoding of lambda terms and bounded prefix extraction.
Encoding: `0` for lambda, `1` for application, `i + 2` for De Bruijn variable `i`.
-/
namespace Limb.Theory.Tape
open Limb.Trap Limb.Trap.Term

def tape : Term → List Nat
  | var i => [i + 2]
  | lam b => 0 :: tape b
  | app f a => 1 :: (tape f ++ tape a)

/-- Extract a prefix of length at most `k` by visiting at most `k` nodes,
avoiding full expansion of shared DAG structures. -/
def first : Nat → List Term → List Nat
  | 0, _ | _, [] => []
  | k + 1, var i :: rest => (i + 2) :: first k rest
  | k + 1, lam b :: rest => 0 :: first k (b :: rest)
  | k + 1, app f a :: rest => 1 :: first k (f :: a :: rest)

theorem correct (k : Nat) (ts : List Term) :
    first k ts = (ts.flatMap tape).take k := by
  induction k generalizing ts with
  | zero => simp [first]
  | succ k ih =>
    cases ts with
    | nil => simp [first]
    | cons t tail => cases t <;> simp [first, tape, ih, List.append_assoc]

theorem one (k : Nat) (t : Term) : first k [t] = (tape t).take k := by
  simp [correct]

end Limb.Theory.Tape
