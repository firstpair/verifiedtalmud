import VerifiedTalmud.Catalog
/-! 68a:9. Asked. Nobody says acquires. -/
namespace Talmud.ChangeOfDomainWithoutDespair
open Catalog

def words : List String := ["אימת", "אילימא", "לפני", "יאוש", "שני", "אמאי", "משלם", "תשלומי", "כפל", "שינוי", "רשות", "בלא", "יאוש", "מי", "איכא", "למ\"ד", "דקני"]

abbrev acquires4881 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אימת", "אילימא", "לפני", "יאוש"]) ∧
    (acquires4881 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["שינוי", "רשות", "בלא", "יאוש", "מי", "איכא", "למ\"ד", "דקני"]) ∧
    (acquires4881 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangeOfDomainWithoutDespair
