import VerifiedTalmud.Catalog
/-! 45a:1. The fragment names food caught in the throat. The preceding question limits the blessing under discussion to water drunk for thirst. Separate the stated sole purpose from drinking to satisfy thirst. Mixed motives are outside the comparison. -/
namespace Talmud.WaterTakenOnlyToDislodgeFood
open Catalog

def words : List String := ["דחנקתיה", "אומצא:"]

abbrev included153 (thirst onlyDislodge : Bool) := thirst && !onlyDislodge

theorem textualCase  :
    ((words.drop 0).take 2 = ["דחנקתיה", "אומצא:"]) ∧
    (words = ["דחנקתיה","אומצא:"] ∧ included153 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 0).take 2 = ["דחנקתיה", "אומצא:"]) ∧
    (included153 t (!t) = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WaterTakenOnlyToDislodgeFood
