import VerifiedTalmud.Catalog
/-! 11b:32. Yes. Incense. -/
namespace Talmud.IncenseIsDifferent
open Catalog

def words : List String := ["שאני", "קטרת"]

abbrev different3677 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["שאני"]) ∧
    (different3677 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["קטרת"]) ∧
    (different3677 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseIsDifferent
