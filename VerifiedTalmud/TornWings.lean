import VerifiedTalmud.Catalog
/-! 31a:1. Torn. Yes. -/
namespace Talmud.TornWings
open Catalog

def words : List String := ["גידפי", "דמיפרמי"]

abbrev torn3687 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["גידפי"]) ∧
    (torn3687 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דמיפרמי"]) ∧
    (torn3687 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TornWings
