import VerifiedTalmud.Catalog
/-! 67b:1. Bake less than five-fourths kav. Five-fourths kav triggers challah. -/
namespace Talmud.DoughBelowChallahMeasure
open Catalog

def words : List String := ["אי", "הכי", "אפילו", "חלה", "נמי", "אפשר", "דאפי", "לה", "פחות", "מחמשת", "רבעים", "קמח", "ועוד"]

abbrev challahDue4449 (quarterKavs : Nat) : Bool := quarterKavs ≥ 5

theorem textualCase  :
    ((words.drop 8).take 5 = ["פחות", "מחמשת", "רבעים", "קמח", "ועוד"]) ∧
    (challahDue4449 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["אפילו", "חלה", "נמי", "אפשר"]) ∧
    (challahDue4449 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoughBelowChallahMeasure
