import VerifiedTalmud.Catalog
/-! 17b:16. Asked. Judea and Galilee. -/
namespace Talmud.JudeaAndGalilee
open Catalog

def words : List String := ["ומאי", "שנא", "יהודה", "וגליל", "דנקט"]

abbrev asked5160 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומאי", "שנא"]) ∧
    (asked5160 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["יהודה", "וגליל", "דנקט"]) ∧
    (asked5160 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaAndGalilee
