import VerifiedTalmud.Catalog
/-! 42a:1. The flag says whether it is for fringes. Fringes may be made from them. -/
namespace Talmud.FringesFromWoolAndLinen
open Catalog

def words : List String := ["הא", "גדילים", "תעשה", "לך", "מהם:"]

abbrev overrides3013 (fringes : Bool) : Bool := fringes

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "גדילים"]) ∧
    (overrides3013 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["תעשה", "לך", "מהם:"]) ∧
    (overrides3013 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FringesFromWoolAndLinen
