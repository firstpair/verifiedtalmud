import VerifiedTalmud.Catalog
/-! 16b:14. In half-damage units the proposed goring analysis can account for the full payment associated with eating. Forewarning changes the amount without moving the proposed classification into the category where the baraita places it. The difficulty remains unresolved. -/
namespace Talmud.TheUnresolvedPlacementOfTheLionCase
open Catalog

def words : List String := ["א\"ה", "מאי", "האי", "דקתני", "לה", "גבי", "תולדה", "דשן", "גבי", "תולדה", "דקרן", "בעי", "למיתנייה", "קשיא"]

abbrev lion541 (forewarned : Bool) := ("goring",if forewarned then 2 else 1)
abbrev heading541 := ("eating",2)

theorem textualCase  :
    ((words.drop 1).take 7 = ["מאי", "האי", "דקתני", "לה", "גבי", "תולדה", "דשן"]) ∧
    ((lion541 true).2 = heading541.2 ∧ (lion541 false).2 ≠ heading541.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 6 = ["גבי", "תולדה", "דקרן", "בעי", "למיתנייה", "קשיא"]) ∧
    ((lion541 f).1 ≠ heading541.1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheUnresolvedPlacementOfTheLionCase
