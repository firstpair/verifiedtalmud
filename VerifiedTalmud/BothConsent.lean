import VerifiedTalmud.Catalog
/-! 102b:8. The flag says whether both consent. They are written. -/
namespace Talmud.BothConsent
open Catalog

def words : List String := ["ת\"ש", "אין", "כותבין", "שטרי", "אירוסין", "ונשואין", "אלא", "מדעת", "שניהם", "הא", "מדעת", "שניהם", "כותבין", "מאי", "לאו", "שטרי", "פסיקתא"]

abbrev written2678 (both : Bool) : Bool := both

theorem textualCase  :
    ((words.drop 1).take 8 = ["אין", "כותבין", "שטרי", "אירוסין", "ונשואין", "אלא", "מדעת", "שניהם"]) ∧
    (written2678 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["הא", "מדעת", "שניהם", "כותבין"]) ∧
    (written2678 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothConsent
