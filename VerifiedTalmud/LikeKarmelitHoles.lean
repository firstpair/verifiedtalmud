import VerifiedTalmud.Catalog
/-! 87b:10. Yes. Holes of a karmelit. -/
namespace Talmud.LikeKarmelitHoles
open Catalog

def words : List String := ["ותיהוי", "כי", "חורי", "כרמלית"]

abbrev karmelit3972 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ותיהוי"]) ∧
    (karmelit3972 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["כי", "חורי", "כרמלית"]) ∧
    (karmelit3972 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeKarmelitHoles
