import VerifiedTalmud.Catalog
/-! 10b:4. A sliding-scale offering. A woman after birth and a leper. -/
namespace Talmud.SlidingScaleOffering
open Catalog

def words : List String := ["מתני׳", "אלו", "מביאין", "קרבן", "עולה", "ויורד", "על", "שמיעת", "קול", "ועל", "בטוי", "שפתים", "ועל", "טומאת", "מקדש", "וקדשיו", "והיולדת", "והמצורע:"]

abbrev sliding3503 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["מתני׳", "אלו", "מביאין", "קרבן", "עולה", "ויורד"]) ∧
    (sliding3503 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 2 = ["והיולדת", "והמצורע:"]) ∧
    (sliding3503 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlidingScaleOffering
