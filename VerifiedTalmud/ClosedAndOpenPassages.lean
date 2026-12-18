import VerifiedTalmud.Catalog
/-! 32a:10. The flag says whether it is completing. Perhaps to complete. -/
namespace Talmud.ClosedAndOpenPassages
open Catalog

def words : List String := ["אמאי", "הכא", "סתומות", "והכא", "פתוחות", "דלמא", "להשלים"]

abbrev refuted3434 (complete : Bool) : Bool := complete

theorem textualCase  :
    ((words.drop 0).take 5 = ["אמאי", "הכא", "סתומות", "והכא", "פתוחות"]) ∧
    (refuted3434 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["דלמא", "להשלים"]) ∧
    (refuted3434 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClosedAndOpenPassages
