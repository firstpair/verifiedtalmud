import VerifiedTalmud.Catalog
/-! 70a:1. The flag says whether it is her child. Not. -/
namespace Talmud.SheIsAnAbomination
open Catalog

def words : List String := ["היא", "תועבה", "ואין", "בניה", "תועבין"]

abbrev abomination2683 (child : Bool) : Bool := !child

theorem textualCase  :
    ((words.drop 0).take 2 = ["היא", "תועבה"]) ∧
    (abomination2683 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ואין", "בניה", "תועבין"]) ∧
    (abomination2683 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheIsAnAbomination
