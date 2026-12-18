import VerifiedTalmud.Catalog
/-! 70a:1. The flag says whether it reflects an individual. He did not say so. -/
namespace Talmud.NotAnIndividualsUnattributed
open Catalog

def words : List String := ["כסתם", "יחידאה", "לא", "אמר"]

abbrev follows3407 (individual : Bool) : Bool := !individual

theorem textualCase  :
    ((words.drop 0).take 1 = ["כסתם"]) ∧
    (follows3407 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["יחידאה", "לא", "אמר"]) ∧
    (follows3407 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAnIndividualsUnattributed
