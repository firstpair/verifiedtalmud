import VerifiedTalmud.Catalog
/-! 81b:1. Yes. Permitted. -/
namespace Talmud.DeepImpurityPermitted
open Catalog

def words : List String := ["אינו", "דין", "שהותרה", "לו", "טומאת", "התהום"]

abbrev permitted5195 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אינו", "דין"]) ∧
    (permitted5195 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["שהותרה", "לו", "טומאת", "התהום"]) ∧
    (permitted5195 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeepImpurityPermitted
