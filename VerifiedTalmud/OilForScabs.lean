import VerifiedTalmud.Catalog
/-! 38b:1. Uses exist. Oil for scabs, honey for camel sores. -/
namespace Talmud.OilForScabs
open Catalog

def words : List String := ["למאי", "חזו", "שמן", "חזי", "לגלדאי", "דבש", "לכתישא", "דגמלי"]

abbrev useful3592 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["למאי", "חזו"]) ∧
    (useful3592 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["שמן", "חזי", "לגלדאי", "דבש", "לכתישא", "דגמלי"]) ∧
    (useful3592 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilForScabs
