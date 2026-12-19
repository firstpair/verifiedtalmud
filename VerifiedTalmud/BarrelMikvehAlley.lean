import VerifiedTalmud.Catalog
/-! 3b:1. Contradiction. None. -/
namespace Talmud.BarrelMikvehAlley
open Catalog

def words : List String := ["איכא", "בינייהו", "למרמי", "חבית", "ומקוה", "ומבוי", "להאיך", "לישנא", "איכא", "למרמינהו", "להני", "לישני", "ליכא", "למרמי"]

abbrev differs4399 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["איכא", "בינייהו", "למרמי", "חבית", "ומקוה", "ומבוי"]) ∧
    (differs4399 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["להני", "לישני", "ליכא", "למרמי"]) ∧
    (differs4399 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarrelMikvehAlley
