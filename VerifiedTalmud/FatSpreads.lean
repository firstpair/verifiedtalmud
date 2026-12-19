import VerifiedTalmud.Catalog
/-! 97a:1. Different. It spreads. -/
namespace Talmud.FatSpreads
open Catalog

def words : List String := ["שאני", "חלב", "דמפעפע"]

abbrev spreads4192 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["שאני", "חלב"]) ∧
    (spreads4192 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["דמפעפע"]) ∧
    (spreads4192 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatSpreads
