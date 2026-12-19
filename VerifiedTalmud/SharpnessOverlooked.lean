import VerifiedTalmud.Catalog
/-! 116b:1. Overlooked. No. -/
namespace Talmud.SharpnessOverlooked
open Catalog

def words : List String := ["אגב", "חורפיה", "לא", "עיין", "בה"]

abbrev examined4425 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["אגב", "חורפיה"]) ∧
    (examined4425 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["לא", "עיין", "בה"]) ∧
    (examined4425 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharpnessOverlooked
