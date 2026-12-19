import VerifiedTalmud.Catalog
/-! 21b:1. Different. Yes. -/
namespace Talmud.MitzvaIsDifferent
open Catalog

def words : List String := ["מצוה", "שאני"]

abbrev different4293 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מצוה"]) ∧
    (different4293 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["שאני"]) ∧
    (different4293 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MitzvaIsDifferent
