import VerifiedTalmud.Catalog
/-! 84a:8. Fine. Asked. -/
namespace Talmud.RockOfCistern
open Catalog

def words : List String := ["תינח", "סלע", "בור", "מאי", "איכא", "למימר"]

abbrev asked5670 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תינח", "סלע"]) ∧
    (asked5670 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["בור", "מאי", "איכא", "למימר"]) ∧
    (asked5670 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RockOfCistern
