import VerifiedTalmud.Catalog
/-! 7b:8. Rebounds. No hole. -/
namespace Talmud.WallWithoutHole
open Catalog

def words : List String := ["זימנין", "משני", "לה", "שאני", "צרור", "וחפץ", "דמיהדר", "ואתי", "זימנין", "משני", "לה", "בכותל", "דלית", "ביה", "חור", "ממאי", "מדקתני", "רישא", "זרק", "למעלה", "מי'", "טפחים", "כזורק", "באויר", "ואי", "ס\"ד", "בכותל", "דאית", "ביה", "חור", "אמאי", "כזורק", "באויר", "הא", "נח", "בחור"]

abbrev rests5177 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 5 = ["שאני", "צרור", "וחפץ", "דמיהדר", "ואתי"]) ∧
    (rests5177 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["בכותל", "דלית", "ביה", "חור"]) ∧
    (rests5177 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallWithoutHole
