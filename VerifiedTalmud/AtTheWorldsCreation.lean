import VerifiedTalmud.Catalog
/-! 10a:1. Yes. The world. -/
namespace Talmud.AtTheWorldsCreation
open Catalog

def words : List String := ["בברייתו", "של", "עולם"]

abbrev atCreation3671 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בברייתו"]) ∧
    (atCreation3671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["של", "עולם"]) ∧
    (atCreation3671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AtTheWorldsCreation
