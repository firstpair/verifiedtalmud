import VerifiedTalmud.Catalog
/-! 19a:5. The flag says whether the place is under the arc, in air. One may not immerse in air. -/
namespace Talmud.ImmersingInTheWaves
open Catalog

def words : List String := ["ומנא", "תימרא", "דלא", "מטבילין", "בכיפין", "דתניא", "מטבילין", "בראשין", "ואין", "מטבילין", "בכיפין", "לפי", "שאין", "מטבילין", "באויר"]

abbrev valid2397 (inAir : Bool) : Bool := !inAir

theorem textualCase  :
    ((words.drop 6).take 5 = ["מטבילין", "בראשין", "ואין", "מטבילין", "בכיפין"]) ∧
    (valid2397 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["לפי", "שאין", "מטבילין", "באויר"]) ∧
    (valid2397 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersingInTheWaves
