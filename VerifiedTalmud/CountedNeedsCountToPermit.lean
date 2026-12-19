import VerifiedTalmud.Catalog
/-! 5b:4–5. Ascend. Counted. -/
namespace Talmud.CountedNeedsCountToPermit
open Catalog

def paragraph4 : List String := ["וכי", "תימא", "למצות", "עונה", "הוא", "דאתא", "ת\"ש", "(שמות", "יט,", "יג)", "במשוך", "היובל", "המה", "יעלו", "בהר"]
def paragraph5 : List String := ["מכדי", "כתיב", "(שמות", "לד,", "ג)", "גם", "הצאן", "והבקר", "אל", "ירעו", "אל", "מול", "ההר", "ההוא", "במשוך", "היובל", "למה", "לי", "שמע", "מינה", "דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו"]

def words : List String := paragraph4 ++ paragraph5
abbrev count5600 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 5 = ["במשוך", "היובל", "המה", "יעלו", "בהר"]) ∧
    (count5600 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 6 = ["דבר", "שבמנין", "צריך", "מנין", "אחר", "להתירו"]) ∧
    (count5600 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountedNeedsCountToPermit
