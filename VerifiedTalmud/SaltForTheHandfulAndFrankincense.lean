import VerifiedTalmud.Catalog
/-! 20a:8–9. Only what is offered on the altar requires salt, not the whole meal offering. The first flag marks a part burned on the altar, the second one that comes with the meal offering in one vessel; the handful requires salt, the remainder does not. The frankincense is burned and comes with the meal offering in one vessel, so it is included; what comes in the vessel requires salt exactly when it is burned. -/
namespace Talmud.SaltForTheHandfulAndFrankincense
open Catalog

def paragraph8 : List String := ["יכול", "תהא", "מנחה", "כולה", "טעונה", "מלח", "ת\"ל", "קרבן", "קרבן", "טעון", "מלח", "ואין", "מנחה", "כולה", "טעונה", "מלח"]
def paragraph9 : List String := ["ואין", "לי", "אלא", "קומץ", "(מנחה)", "מנין", "לרבות", "את", "הלבונה", "מרבה", "אני", "את", "הלבונה", "שכן", "באה", "עמה", "בכלי", "אחד"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsSalt (burned sameVessel : Bool) : Bool := burned && sameVessel

theorem textualCase  :
    ((words.drop 8).take 8 = ["קרבן", "טעון", "מלח", "ואין", "מנחה", "כולה", "טעונה", "מלח"]) ∧
    (needsSalt true true = true ∧ needsSalt false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 25).take 9 = ["מרבה", "אני", "את", "הלבונה", "שכן", "באה", "עמה", "בכלי", "אחד"]) ∧
    (needsSalt b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SaltForTheHandfulAndFrankincense
