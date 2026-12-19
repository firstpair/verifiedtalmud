import VerifiedTalmud.Catalog
/-! 38a:1. Intermittently. No. -/
namespace Talmud.Intermittently
open Catalog

def words : List String := ["בסירוגין"]

abbrev continuous3675 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["בסירוגין"]) ∧
    (continuous3675 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["בסירוגין"]) ∧
    (continuous3675 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.Intermittently
