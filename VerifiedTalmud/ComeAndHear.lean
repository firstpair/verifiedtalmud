import VerifiedTalmud.Catalog
/-! 102b:10. Come hear. Come hear. -/
namespace Talmud.ComeAndHear
open Catalog

def words : List String := ["ת\"ש"]

abbrev proof4537 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (proof4537 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ת\"ש"]) ∧
    (proof4537 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComeAndHear
