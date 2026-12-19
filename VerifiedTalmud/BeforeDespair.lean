import VerifiedTalmud.Catalog
/-! 112a:1. Yes. Before it. -/
namespace Talmud.BeforeDespair
open Catalog

def words : List String := ["לפני", "יאוש"]

abbrev before4430 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לפני"]) ∧
    (before4430 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["יאוש"]) ∧
    (before4430 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeDespair
