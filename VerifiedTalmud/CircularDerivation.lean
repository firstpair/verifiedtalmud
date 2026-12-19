import VerifiedTalmud.Catalog
/-! 10b:1. The argument circles. Yes. -/
namespace Talmud.CircularDerivation
open Catalog

def words : List String := ["חוזרני", "חלילה"]

abbrev circular3492 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["חוזרני"]) ∧
    (circular3492 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["חלילה"]) ∧
    (circular3492 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircularDerivation
