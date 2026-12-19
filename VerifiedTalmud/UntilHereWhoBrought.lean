import VerifiedTalmud.Catalog
/-! 6a:1. Asked. Asked. -/
namespace Talmud.UntilHereWhoBrought
open Catalog

def words : List String := ["עד", "הכא", "מאן", "אתייה"]

abbrev asked4103 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["עד", "הכא"]) ∧
    (asked4103 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מאן", "אתייה"]) ∧
    (asked4103 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilHereWhoBrought
