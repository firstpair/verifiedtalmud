import VerifiedTalmud.Catalog
/-! 17a:1. He designates by name; the flag says whether it is poor man’s tithe. No. -/
namespace Talmud.CallingTheName
open Catalog

def words : List String := ["קורא", "את", "השם", "ואינו", "צריך", "להפריש"]

abbrev separate2757 (poorTithe : Bool) : Bool := !poorTithe

theorem textualCase  :
    ((words.drop 0).take 3 = ["קורא", "את", "השם"]) ∧
    (separate2757 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ואינו", "צריך", "להפריש"]) ∧
    (separate2757 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CallingTheName
