import VerifiedTalmud.Catalog
/-! 60b:1–3. Fix the three calls from the baraita. The actual tenth retains sanctity despite its label. Model proximity within this sequence only. Exclude the actual tenth from the additional cases. -/
namespace Talmud.TenthAnimalAndItsNeighbors
open Catalog

def paragraph1 : List String := ["קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי:", "ת\"ר", "מנין", "שאם", "קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "ששלשתן", "מקודשין"]
def paragraph2 : List String := ["ת\"ל", "(ויקרא", "כז,", "לב)", "וכל", "מעשר", "בקר", "וצאן", "כל", "אשר", "יעבור", "תחת", "השבט", "העשירי", "יהיה", "קדש", "יכול", "שאני", "מרבה", "אף", "שמיני", "ושנים", "עשר"]
def paragraph3 : List String := ["אמרת", "הואיל", "והוא", "קדוש", "וטעותו", "מתקדשת", "מה", "הוא", "אינו", "מקודש", "אלא", "בסמוך", "אף", "טעותו", "אינה", "מתקדשת", "אלא", "בסמוך"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev holyPosition (position : Nat) (calledTen : Bool) := position = 10 ∨ (calledTen = true ∧ (position + 1 = 10 ∨ position = 11))

theorem textualCase (n : Nat) :
    ((words.drop 11).take 10 = ["קרא", "לתשיעי", "עשירי", "ולעשירי", "תשיעי", "ולאחד", "עשר", "עשירי", "ששלשתן", "מקודשין"]) ∧
    (holyPosition 9 true ∧ holyPosition 10 false ∧ holyPosition 11 true ∧ ¬ holyPosition (12+n) true) := by
  refine ⟨by decide, ?_⟩
  simp [holyPosition] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 37).take 7 = ["יכול", "שאני", "מרבה", "אף", "שמיני", "ושנים", "עשר"] ∧
     (words.drop 56).take 6 = ["אף", "טעותו", "אינה", "מתקדשת", "אלא", "בסמוך"]) ∧
    (holyPosition n true ∧ ¬ holyPosition n false ↔ n = 9 ∨ n = 11) := by
  refine ⟨by decide, ?_⟩
  simp [holyPosition] <;> omega

end Talmud.TenthAnimalAndItsNeighbors
