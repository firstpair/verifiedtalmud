import VerifiedTalmud.Catalog
/-! 17b:20. Permitted. Yes. -/
namespace Talmud.ItIsPermitted
open Catalog

def words : List String := ["מותר"]

abbrev permitted3825 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    (permitted3825 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מותר"]) ∧
    (permitted3825 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItIsPermitted
