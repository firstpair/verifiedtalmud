import VerifiedTalmud.Catalog
/-! 31b:1. Asked. Demai. -/
namespace Talmud.LodgingDemai
open Catalog

def words : List String := ["ואת", "אכסניא", "דמאי"]

abbrev demai3959 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואת"]) ∧
    (demai3959 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["אכסניא", "דמאי"]) ∧
    (demai3959 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LodgingDemai
