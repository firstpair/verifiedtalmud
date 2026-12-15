import VerifiedTalmud.Catalog
/-! 69a:4. Levi here is the stipulated personal name of an unspecified priest. This is a literary comparison of the spellings. Count the direction words in the two formulas without assuming any efficacy or identifying the formula as a speaker. -/
namespace Talmud.TwoBackwardInscriptions
open Catalog

def words : List String := ["לדמא", "דאתי", "מנחירא", "ליתי", "גברא", "כהן", "דשמיה", "לוי", "וליכתוב", "ליה", "לוי", "למפרע", "ואי", "לא", "ליתי", "איניש", "מעלמא", "וניכתוב", "ליה", "אנא", "פפי", "שילא", "בר", "סומקי", "למפרע"]

abbrev nameLetters := "לוי".toList
abbrev markers := words.filter (· == "למפרע")

theorem textualCase  :
    ((words.drop 5).take 3 = ["כהן", "דשמיה", "לוי"] ∧
     (words.drop 8).take 4 = ["וליכתוב", "ליה", "לוי", "למפרע"]) ∧
    (words[7]? = some "לוי" ∧ nameLetters.reverse = "יול".toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["ואי", "לא", "ליתי", "איניש", "מעלמא"] ∧
     (words.drop 19).take 6 = ["אנא", "פפי", "שילא", "בר", "סומקי", "למפרע"]) ∧
    (markers.length = 2 ∧ words.getLast? = some "למפרע") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBackwardInscriptions
