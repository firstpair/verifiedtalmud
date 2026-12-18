import VerifiedTalmud.Catalog
/-! 25a:9. Distance in handbreadths. Yes. -/
namespace Talmud.PartitionFourFromTheMound
open Catalog

def words : List String := ["הרחיק", "מן", "התל", "ד'", "ועשה", "מחיצה", "הועיל"]

abbrev effective2913 (distance : Nat) : Bool := distance ≥ 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["הרחיק", "מן", "התל", "ד'"]) ∧
    (effective2913 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["ועשה", "מחיצה", "הועיל"]) ∧
    (effective2913 4 = true ∧ effective2913 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionFourFromTheMound
