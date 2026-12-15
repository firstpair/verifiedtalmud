import VerifiedTalmud.Catalog
/-! 59a:13–15. Record Israel first and the other nations second. Use the cited prohibition as the example of repetition. Test the baraita’s two branches against the stated objection to a prohibition for other nations alone. Leave subsequent challenges open. -/
namespace Talmud.RepetitionAtSinaiAndTheTwoAudiences
open Catalog

def paragraph13 : List String := ["אמר", "מר", "כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה", "אדרבה", "מדנשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח"]
def paragraph14 : List String := ["מדאיתני", "עבודת", "כוכבים", "בסיני", "ואשכחן", "דענש", "עובדי", "כוכבים", "עילווה", "ש\"מ", "לזה", "ולזה", "נאמרה:"]
def paragraph15 : List String := ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח:", "אדרבה", "מדלא", "נישנית", "בסיני", "לבני", "נח", "נאמרה", "ולא", "לישראל", "ליכא", "מידעם", "דלישראל", "שרי", "ולעובד", "כוכבים", "אסור"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev addressed (repeated : Bool) := (true,repeated)
abbrev asymmetry (israel nations : Bool) := nations && !israel

theorem textualCase  :
    ((words.drop 2).take 10 = ["כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"] ∧
     (words.drop 20).take 4 = ["מדאיתני", "עבודת", "כוכבים", "בסיני"]) ∧
    (addressed true = (true,true) ∧ addressed true ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 10 = ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח:"] ∧
     (words.drop 52).take 7 = ["ליכא", "מידעם", "דלישראל", "שרי", "ולעובד", "כוכבים", "אסור"]) ∧
    (asymmetry (addressed r).1 (addressed r).2 = false ∧ asymmetry false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepetitionAtSinaiAndTheTwoAudiences
