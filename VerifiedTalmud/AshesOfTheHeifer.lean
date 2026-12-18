import VerifiedTalmud.Catalog
/-! 52a:1. The flag says whether benefit is from the ashes. No. -/
namespace Talmud.AshesOfTheHeifer
open Catalog

def words : List String := ["באפרה", "אין", "מועלין"]

abbrev misuse2681 (ashes : Bool) : Bool := !ashes

theorem textualCase  :
    ((words.drop 0).take 1 = ["באפרה"]) ∧
    (misuse2681 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["באפרה", "אין", "מועלין"]) ∧
    (misuse2681 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshesOfTheHeifer
