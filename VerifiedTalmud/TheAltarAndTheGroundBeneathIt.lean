import VerifiedTalmud.Catalog
/-! 62a:1. The requirement of attachment to earth at the end of 61b excludes building on arches. This continuation adds tunnels. Compare with testing arches alone. This test concerns what supports the altar. It does not classify the channels for libations mentioned earlier. -/
namespace Talmud.TheAltarAndTheGroundBeneathIt
open Catalog

def words : List String := ["ולא", "על", "גבי", "מחילות"]

abbrev supported977 (arches tunnels : Bool) := !arches && !tunnels

theorem textualCase (a t : Bool) :
    ((words.drop 0).take 4 = ["ולא", "על", "גבי", "מחילות"]) ∧
    (supported977 a t ≠ (!a) ↔ a = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (a t : Bool) :
    ((words.drop 0).take 4 = ["ולא", "על", "גבי", "מחילות"]) ∧
    (supported977 a t = true ↔ a = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.TheAltarAndTheGroundBeneathIt
