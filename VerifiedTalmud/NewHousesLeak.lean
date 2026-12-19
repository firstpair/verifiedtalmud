import VerifiedTalmud.Catalog
/-! 43a:3. Vessel. New houses. -/
namespace Talmud.NewHousesLeak
open Catalog

def words : List String := ["נותנין", "כלי", "תחת", "הדלף", "בשבת", "בבתי", "חדתי", "דשכיחי", "דדלפי"]

abbrev permitted5055 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["נותנין", "כלי", "תחת", "הדלף", "בשבת"]) ∧
    (permitted5055 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["בבתי", "חדתי", "דשכיחי", "דדלפי"]) ∧
    (permitted5055 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewHousesLeak
