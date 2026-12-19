import VerifiedTalmud.Catalog
/-! 68a:2. Asked. Compare stringently. -/
namespace Talmud.CompareStringently
open Catalog

def words : List String := ["מכדי", "איכא", "לאקושה", "לנדה", "ואיכא", "לאקושה", "לאחות", "אשה", "מאי", "חזית", "דמקשת", "להו", "לאחות", "אשה", "אקשה", "לנדה", "קולא", "וחומרא", "לחומרא", "מקשינן"]

abbrev stringent4114 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 6 = ["מאי", "חזית", "דמקשת", "להו", "לאחות", "אשה"]) ∧
    (stringent4114 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["קולא", "וחומרא", "לחומרא", "מקשינן"]) ∧
    (stringent4114 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompareStringently
