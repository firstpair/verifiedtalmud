import VerifiedTalmud.Catalog
/-! 80b:6–7. Holding other conditions fixed, the proposed extra prohibition requires that the general rule cover prematurity. The baraita answers with the same class of disqualifications and prohibition. Application to prematurity remains under discussion. -/
namespace Talmud.PrematurityAndTheGeneralDisqualification
open Catalog

def paragraph6 : List String := ["ולילקי", "נמי", "משום", "לאו", "דמחוסר", "זמן", "דתניא", "מנין", "לכל", "הפסולין", "שבשור", "ושבשה", "שהוא", "בלא", "ירצה"]
def paragraph7 : List String := ["ת\"ל", "(ויקרא", "כב,", "כג)", "ושור", "ושה", "שרוע", "וקלוט", "וגו'", "לימד", "על", "הפסולין", "שבשור", "ושבשה", "שהוא", "בלא", "ירצה"]

def words : List String := paragraph6 ++ paragraph7
abbrev extra130 (premature covered : Bool) := premature && covered

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ולילקי", "נמי", "משום", "לאו", "דמחוסר", "זמן"]) ∧
    (extra130 true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 7).take 8 = ["מנין", "לכל", "הפסולין", "שבשור", "ושבשה", "שהוא", "בלא", "ירצה"] ∧
     (words.drop 24).take 8 = ["לימד", "על", "הפסולין", "שבשור", "ושבשה", "שהוא", "בלא", "ירצה"]) ∧
    (paragraph6.drop 9 = paragraph7.drop 11 ∧ (paragraph6.drop 9).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrematurityAndTheGeneralDisqualification
