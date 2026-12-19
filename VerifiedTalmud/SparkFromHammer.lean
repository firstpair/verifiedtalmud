import VerifiedTalmud.Catalog
/-! 62b:1. From hammer. Liable. -/
namespace Talmud.SparkFromHammer
open Catalog

def words : List String := ["מתני׳", "גץ", "שיצא", "מתחת", "הפטיש", "והזיק", "חייב"]

abbrev liable5342 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["גץ", "שיצא", "מתחת", "הפטיש"]) ∧
    (liable5342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["והזיק", "חייב"]) ∧
    (liable5342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SparkFromHammer
