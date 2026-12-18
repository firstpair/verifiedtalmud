import VerifiedTalmud.Catalog
/-! 60a:9. The flag says whether the blood is still in the body; on bread it must be scraped off. He may suck it without concern. -/
namespace Talmud.BloodOnBreadAndBetweenTeeth
open Catalog

def words : List String := ["וחלופא", "בדם", "כדתניא", "דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו", "שבין", "השינים", "מוצצו", "ואינו", "חושש"]

abbrev permitted2528 (stillInBody : Bool) : Bool := stillInBody

theorem textualCase  :
    ((words.drop 3).take 6 = ["דם", "שעל", "גבי", "ככר", "גוררו", "ואוכלו"]) ∧
    (permitted2528 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["שבין", "השינים", "מוצצו", "ואינו", "חושש"]) ∧
    (permitted2528 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOnBreadAndBetweenTeeth
