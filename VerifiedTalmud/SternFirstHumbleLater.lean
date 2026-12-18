import VerifiedTalmud.Catalog
/-! 11b:1. Stern; the flag says whose proclamation was more modest. Humble, yet less modest in writing. -/
namespace Talmud.SternFirstHumbleLater
open Catalog

def words : List String := ["תקיפאי", "קדמאי", "לעינוותני", "בתראי"]

abbrev modest3032 (earlier : Bool) : Bool := earlier

theorem textualCase  :
    ((words.drop 0).take 2 = ["תקיפאי", "קדמאי"]) ∧
    (modest3032 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לעינוותני", "בתראי"]) ∧
    (modest3032 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SternFirstHumbleLater
