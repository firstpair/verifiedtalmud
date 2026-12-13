import VerifiedTalmud.Catalog
/-! 18b:7. Abaye’s comparison of four routes. True denotes the Land of Israel, false Babylonia. Track the exception to the usual rule. -/
namespace Talmud.TravelAsymmetry
open Catalog

def exceptionRoute (p : Person) (a b : Bool) := p = «abaye» && !a && b


theorem oneWay (a b : Bool) :
    (exceptionRoute «abaye» a b || exceptionRoute «abaye» b a) = true ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem intermediate (a b c : Bool) (h : exceptionRoute «abaye» a c) :
    exceptionRoute «abaye» a b ≠ exceptionRoute «abaye» b c := by cases a <;> cases b <;> cases c <;> revert h <;> decide

end Talmud.TravelAsymmetry
