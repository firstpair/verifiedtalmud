import VerifiedTalmud.Catalog
/-! 77a:14–15. Under the stated maternal slaughter, without emergence this concern cannot exclude the placenta. With partial emergence the possibility that the fetal head already emerged is sufficient for exclusion. The verse is described as support. -/
namespace Talmud.PlacentaAndThePossibilityOfPriorBirth
open Catalog

def paragraph14 : List String := ["גמ׳", "מנא", "הני", "מילי", "דת\"ר", "(דברים", "יד,", "ו)", "כל", "בהמה", "תאכלו", "לרבות", "את", "השליא", "יכול", "אפילו", "יצתה", "מקצתה", "ת\"ל", "אותה", "אותה", "ולא", "שליתה"]
def paragraph15 : List String := ["מכדי", "אין", "שליא", "בלא", "ולד", "למה", "לי", "קרא", "קרא", "אסמכתא", "בעלמא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev covered137 (emerged possibleBirth : Bool) := !(emerged && possibleBirth)

theorem textualCase (p : Bool) :
    ((words.drop 8).take 6 = ["כל", "בהמה", "תאכלו", "לרבות", "את", "השליא"] ∧
     (words.drop 14).take 4 = ["יכול", "אפילו", "יצתה", "מקצתה"]) ∧
    (covered137 false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 20).take 3 = ["אותה", "ולא", "שליתה"] ∧
     (words.drop 23).take 5 = ["מכדי", "אין", "שליא", "בלא", "ולד"] ∧
     (words.drop 31).take 3 = ["קרא", "אסמכתא", "בעלמא:"]) ∧
    (covered137 true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PlacentaAndThePossibilityOfPriorBirth
