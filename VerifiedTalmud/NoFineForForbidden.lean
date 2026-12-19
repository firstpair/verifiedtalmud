import VerifiedTalmud.Catalog
/-! 35b:7–8. No fine. Asked. -/
namespace Talmud.NoFineForForbidden
open Catalog

def paragraph7 : List String := ["ת\"ר", "עריות", "ושניות", "לעריות", "אין", "להן", "לא", "קנס", "ולא", "פיתוי", "הממאנת", "אין", "לה", "לא", "קנס", "ולא", "פיתוי", "איילונית", "אין", "לה", "לא", "קנס", "ולא", "פיתוי", "והיוצאת", "משום", "שם", "רע", "אין", "לה", "לא", "קנס", "ולא", "פיתוי"]
def paragraph8 : List String := ["מאי", "עריות", "ומאי", "שניות", "לעריות", "אילימא", "עריות"]

def words : List String := paragraph7 ++ paragraph8
abbrev fine4892 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 9 = ["עריות", "ושניות", "לעריות", "אין", "להן", "לא", "קנס", "ולא", "פיתוי"]) ∧
    (fine4892 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 5 = ["מאי", "עריות", "ומאי", "שניות", "לעריות"]) ∧
    (fine4892 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFineForForbidden
