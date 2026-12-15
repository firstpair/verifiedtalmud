import VerifiedTalmud.Catalog
/-! 6b:10–11. Fix the distance between the verses. The strict opinion already rejects the derivation on this ground. Even permission to bridge distance presupposes a common subject. -/
namespace Talmud.SeparatedVersesAndTheSingleSubjectLimit
open Catalog

def paragraph10 : List String := ["אי", "הכי", "אפילו", "בתרי", "ענייני", "נמי", "הניחא", "למאן", "דאמר", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותו", "בכלל", "ופרט", "שפיר", "אלא", "למאן", "דאמר", "דנין", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["אפילו", "למ\"ד", "דנין", "הני", "מילי", "בחד", "עניינא", "אבל", "בתרי", "ענייני", "אין", "דנין:"]

def words : List String := paragraph10 ++ paragraph11
abbrev derive (allowsDistance sameSubject : Bool) := allowsDistance && sameSubject

theorem textualCase (s : Bool) :
    ((words.drop 9).take 10 = ["כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותו", "בכלל", "ופרט"]) ∧
    (derive false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 30).take 9 = ["הני", "מילי", "בחד", "עניינא", "אבל", "בתרי", "ענייני", "אין", "דנין:"]) ∧
    (derive true s ≠ derive false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeparatedVersesAndTheSingleSubjectLimit
