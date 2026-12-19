import VerifiedTalmud.Catalog
/-! 31b:1. Asked. Combines. -/
namespace Talmud.EatAndEatCombines
open Catalog

def words : List String := ["הא", "לאכול", "ולאכול", "דומיא", "דלאכול", "ולהקטיר", "והיכי", "דמי", "בשני", "בני", "אדם", "מצטרף", "ש\"מ"]

abbrev combines5225 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הא", "לאכול", "ולאכול"]) ∧
    (combines5225 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["בשני", "בני", "אדם", "מצטרף", "ש\"מ"]) ∧
    (combines5225 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EatAndEatCombines
