import VerifiedTalmud.Catalog
/-! 21b:1. Yes. The deep. -/
namespace Talmud.GraveOfTheDeep
open Catalog

def words : List String := ["בקבר", "התהום"]

abbrev deep4679 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בקבר"]) ∧
    (deep4679 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["התהום"]) ∧
    (deep4679 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GraveOfTheDeep
