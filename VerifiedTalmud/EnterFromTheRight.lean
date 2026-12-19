import VerifiedTalmud.Catalog
/-! 136a:1. From the right. Right. -/
namespace Talmud.EnterFromTheRight
open Catalog

def words : List String := ["דרך", "ביאתך", "מן", "הימין"]

abbrev right4049 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["דרך", "ביאתך"]) ∧
    (right4049 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מן", "הימין"]) ∧
    (right4049 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnterFromTheRight
