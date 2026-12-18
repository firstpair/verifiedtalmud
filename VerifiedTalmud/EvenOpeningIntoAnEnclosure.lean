import VerifiedTalmud.Catalog
/-! 67b:1. The flag says whether it opens to an enclosure. Opening to an enclosure. -/
namespace Talmud.EvenOpeningIntoAnEnclosure
open Catalog

def words : List String := ["אפי'", "פתוח", "לקרפף"]

abbrev mainEntrance3244 (enclosure : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אפי'"]) ∧
    (mainEntrance3244 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["פתוח", "לקרפף"]) ∧
    (mainEntrance3244 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenOpeningIntoAnEnclosure
