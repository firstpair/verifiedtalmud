import VerifiedTalmud.Catalog
/-! 66a:1. To the seller. Decree due to the goat. -/
namespace Talmud.BullDecreeForGoat
open Catalog

def words : List String := ["ואם", "נתעברה", "נתעברה", "למוכר", "התינח", "שעיר", "פר", "מאי", "איכא", "למימר", "גזירה", "פר", "אטו", "שעיר"]

abbrev decree4078 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואם", "נתעברה", "נתעברה", "למוכר"]) ∧
    (decree4078 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["גזירה", "פר", "אטו", "שעיר"]) ∧
    (decree4078 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullDecreeForGoat
