import VerifiedTalmud.Catalog
/-! 117b:16. Into garden. Clear stones. -/
namespace Talmud.WallFellIntoGarden
open Catalog

def words : List String := ["מי", "שהיה", "כותלו", "סמוך", "לגינת", "חבירו", "ונפל", "ואמר", "לו", "פנה", "אבניך", "ואמר", "לו"]

abbrev asked5413 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מי", "שהיה", "כותלו", "סמוך", "לגינת", "חבירו", "ונפל"]) ∧
    (asked5413 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ואמר", "לו", "פנה", "אבניך"]) ∧
    (asked5413 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallFellIntoGarden
