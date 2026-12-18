import VerifiedTalmud.Catalog
/-! 40b:1. The flag says whether it was guarded from the harvest. In a trough. -/
namespace Talmud.WheatInATrough
open Catalog

def words : List String := ["מנקטא", "ליה", "אימיה", "בארבי:"]

abbrev guarded2611 (fromHarvest : Bool) : Bool := fromHarvest

theorem textualCase  :
    ((words.drop 0).take 3 = ["מנקטא", "ליה", "אימיה"]) ∧
    (guarded2611 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["בארבי:"]) ∧
    (guarded2611 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WheatInATrough
