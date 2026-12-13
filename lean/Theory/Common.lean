import Trap

/-!
Shared combinator definitions and basic normality lemmas for `Limb.Theory`.
-/
namespace Limb.Theory.Common
open Limb.Trap Limb.Trap.Term

/-- Identity combinator `λx. x`. -/
def I : Term := lam (var 0)

/-- Self-application combinator `λx. x x`. -/
def delta : Term := lam (app (var 0) (var 0))

/-- The identity combinator is in beta normal form. -/
theorem normal_I : Normal I := by
  rintro ⟨_, s⟩
  cases s with
  | body p => cases p

end Limb.Theory.Common
