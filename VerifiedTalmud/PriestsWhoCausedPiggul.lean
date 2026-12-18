import VerifiedTalmud.Catalog
/-! 54b:6. The flag says whether they acted intentionally. When intentional. -/
namespace Talmud.PriestsWhoCausedPiggul
open Catalog

def words : List String := ["מתני׳", "הכהנים", "שפגלו", "במקדש", "מזידין", "חייבין:"]

abbrev liable2750 (intentional : Bool) : Bool := intentional

theorem textualCase  :
    ((words.drop 1).take 3 = ["הכהנים", "שפגלו", "במקדש"]) ∧
    (liable2750 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["מזידין", "חייבין:"]) ∧
    (liable2750 true = true ∧ liable2750 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsWhoCausedPiggul
