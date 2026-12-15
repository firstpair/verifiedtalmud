import VerifiedTalmud.Catalog
/-! 27b:1. Restrict the test to the sex requirements for these two nazirite offerings. Assume both animals are otherwise suitable. The variable specifies whether the first animal, assigned to the sin offering, is female. -/
namespace Talmud.DistinctAnimalsForNaziriteOfferings
open Catalog

def words : List String := ["מי", "מצית", "אמרת", "הדין", "דחטאת", "תקרב", "עולה", "הכא", "נקבה", "הכא", "זכר"]

abbrev eligible (sinOffering female : Bool) := sinOffering == female

theorem textualCase (f : Bool) :
    ((words.drop 0).take 11 = ["מי", "מצית", "אמרת", "הדין", "דחטאת", "תקרב", "עולה", "הכא", "נקבה", "הכא", "זכר"]) ∧
    (¬ (eligible true f = true ∧ eligible false f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 7).take 4 = ["הכא", "נקבה", "הכא", "זכר"]) ∧
    ((eligible true f && eligible false (!f)) = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DistinctAnimalsForNaziriteOfferings
