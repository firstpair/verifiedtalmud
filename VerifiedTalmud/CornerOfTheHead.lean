import VerifiedTalmud.Catalog
/-! 20b:6. End of the head. Levels temples to ear and forehead. -/
namespace Talmud.CornerOfTheHead
open Catalog

def words : List String := ["והמקיף", "פאת", "ראשו", "וכו':", "ת\"ר", "פאת", "ראשו", "סוף", "ראשו", "ואיזהו", "סוף", "ראשו", "זה", "המשוה", "צדעיו", "לאחורי", "אזנו", "ולפדחתו"]

abbrev corner3814 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["פאת", "ראשו", "סוף", "ראשו"]) ∧
    (corner3814 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["זה", "המשוה", "צדעיו", "לאחורי", "אזנו", "ולפדחתו"]) ∧
    (corner3814 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CornerOfTheHead
