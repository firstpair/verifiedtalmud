import VerifiedTalmud.Catalog
/-! 49a:1. The three flags mark planting the nut, sinking the shoot and grafting; what grows from any of these is permitted. Sinking the shoot, without planting or grafting, already yields a permitted growth. -/
namespace Talmud.PlantedSunkOrGraftedOrlaNut
open Catalog

def words : List String := ["שאם", "נטע", "והבריך", "והרכיב", "מותר"]

abbrev growthPermitted (planted sunk grafted : Bool) : Bool := planted || sunk || grafted

theorem textualCase (p s g : Bool) :
    ((words.drop 0).take 5 = ["שאם", "נטע", "והבריך", "והרכיב", "מותר"]) ∧
    (growthPermitted p s g = true ↔ (p = true ∨ s = true ∨ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases g <;> decide

theorem consequence  :
    ((words.drop 2).take 3 = ["והבריך", "והרכיב", "מותר"]) ∧
    (growthPermitted false true false = true ∧ growthPermitted false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlantedSunkOrGraftedOrlaNut
