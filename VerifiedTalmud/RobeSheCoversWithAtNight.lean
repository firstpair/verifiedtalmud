import VerifiedTalmud.Catalog
/-! 57b:4. The flag marks a robe used as a cover at night. A stain anywhere on it renders her impure. Because the robe turns about in the night, so any spot may have touched her body; for a robe worn only by day the position matters. -/
namespace Talmud.RobeSheCoversWithAtNight
open Catalog

def words : List String := ["היתה", "פושטתו", "ומתכסה", "בו", "בלילה", "כל", "מקום", "שנמצא", "בו", "כתם", "טמאה", "מפני", "שהוא", "חוזר", "וכן", "בפוליוס"]

abbrev impureAnywhere (coversAtNight : Bool) : Bool := coversAtNight

theorem textualCase  :
    ((words.drop 0).take 5 = ["היתה", "פושטתו", "ומתכסה", "בו", "בלילה"]) ∧
    (impureAnywhere true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["מפני", "שהוא", "חוזר"]) ∧
    (impureAnywhere false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobeSheCoversWithAtNight
