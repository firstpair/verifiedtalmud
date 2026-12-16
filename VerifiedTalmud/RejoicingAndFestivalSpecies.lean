import VerifiedTalmud.Catalog
/-! 8b:1. Classify one offering at a time. Either flock or herd can supply a Festival peace-offering and hence qualifies here. Neither a bird nor a meal-offering is a source of the Festival peace-offering. -/
namespace Talmud.RejoicingAndFestivalSpecies
open Catalog

def words : List String := ["מי", "שחגיגה", "באה", "מהם", "יצאו", "אלו", "שאין", "חגיגה", "באה", "מהם"]

abbrev rejoices564 (flock herd bird meal : Bool) := (flock || herd) && !(bird || meal)

theorem textualCase (f : Bool) :
    ((words.drop 0).take 4 = ["מי", "שחגיגה", "באה", "מהם"]) ∧
    (rejoices564 f (!f) false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    ((words.drop 4).take 6 = ["יצאו", "אלו", "שאין", "חגיגה", "באה", "מהם"]) ∧
    (rejoices564 false false b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RejoicingAndFestivalSpecies
