import VerifiedTalmud.Catalog
/-! 17a:8. Asked. A firm peg. -/
namespace Talmud.PegThatWillNotMove
open Catalog

def words : List String := ["אמר", "ליה", "אין", "והא", "זמנין", "לא", "אמרת", "לן", "הכי", "אמר", "ליה", "יתד", "היא", "שלא", "תמוט:"]

abbrev firm4509 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["והא", "זמנין", "לא", "אמרת", "לן", "הכי"]) ∧
    (firm4509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["יתד", "היא", "שלא", "תמוט:"]) ∧
    (firm4509 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PegThatWillNotMove
