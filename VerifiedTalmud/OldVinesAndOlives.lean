import VerifiedTalmud.Catalog
/-! 109b:10. Come hear. Old vines and olives. -/
namespace Talmud.OldVinesAndOlives
open Catalog

def words : List String := ["ת\"ש", "נפלו", "לה", "גפנים", "וזיתים", "זקנים"]

abbrev asked4927 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ת\"ש", "נפלו", "לה"]) ∧
    (asked4927 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["גפנים", "וזיתים", "זקנים"]) ∧
    (asked4927 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldVinesAndOlives
