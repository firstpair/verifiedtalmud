import VerifiedTalmud.Catalog
/-! 36a:21. Yes. That case. -/
namespace Talmud.ThereItIsDifferent
open Catalog

def words : List String := ["שאני", "התם"]

abbrev different3633 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["שאני"]) ∧
    (different3633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["התם"]) ∧
    (different3633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThereItIsDifferent
