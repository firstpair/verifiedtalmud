import VerifiedTalmud.Catalog
/-! 66a:1. That. Not. -/
namespace Talmud.NotTearKetubaDocument
open Catalog

def words : List String := ["לומר", "שאין", "מקרעין", "שטר", "כתובה"]

abbrev torn5626 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["לומר"]) ∧
    (torn5626 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["שאין", "מקרעין", "שטר", "כתובה"]) ∧
    (torn5626 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotTearKetubaDocument
