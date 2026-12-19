import VerifiedTalmud.Catalog
/-! 77b:1. Separate. Separate. -/
namespace Talmud.SeparateBodiesNames
open Catalog

def words : List String := ["הרי", "גופין", "מוחלקים", "הרי", "שמות", "מוחלקים"]

abbrev separate5675 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הרי", "גופין", "מוחלקים"]) ∧
    (separate5675 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["הרי", "שמות", "מוחלקים"]) ∧
    (separate5675 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparateBodiesNames
