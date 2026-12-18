import VerifiedTalmud.Catalog
/-! 3b:1. Its interior. Its entrance. -/
namespace Talmud.InteriorOrEntranceSpace
open Catalog

def words : List String := ["חלל", "סוכה", "תנן", "חלל", "מבוי", "תנן"]

abbrev measured3334 (sukka : Bool) : String := if sukka then "interior" else "entrance"

theorem textualCase  :
    ((words.drop 0).take 3 = ["חלל", "סוכה", "תנן"]) ∧
    (measured3334 true = "interior") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["חלל", "מבוי", "תנן"]) ∧
    (measured3334 false = "entrance") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InteriorOrEntranceSpace
