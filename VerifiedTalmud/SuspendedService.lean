import VerifiedTalmud.Catalog
/-! 26a:18. Abaye’s two exceptions. Classify the cases in the discussion as suspended slaughter, suspended reception or one of the remaining cases. -/
namespace Talmud.SuspendedService
open Catalog

inductive Case where | slaughter | reception | other deriving DecidableEq
def fit (p : Person) (higher : Bool) (c : Case) :=
  p = «abaye» && (if higher then c == .slaughter else c != .reception)


theorem exceptionCases (c : Case) :
    fit «abaye» true c ≠ fit «abaye» false c ↔ c = .other := by cases c <;> decide

theorem identify (x y : Case) :
    (∀ high, fit «abaye» high x = fit «abaye» high y) ↔ x = y := by cases x <;> cases y <;> simp [Bool.forall_bool,fit]

end Talmud.SuspendedService
