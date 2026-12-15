import VerifiedTalmud.Catalog
/-! 34a:20. Track gentle handling, inclusion of the entire amount and avoidance of scattering separately. Compare the full conjunction with the first two requirements alone. -/
namespace Talmud.ThreeReadingsOfThePlacementClause
open Catalog

def words : List String := ["דתניא", "ושמו", "בנחת", "ושמו", "כולו", "ושמו", "שלא", "יפזר"]

abbrev placed (gentle whole scattered : Bool) := gentle && whole && !scattered

theorem textualCase (g w : Bool) :
    ((words.drop 1).take 7 = ["ושמו", "בנחת", "ושמו", "כולו", "ושמו", "שלא", "יפזר"]) ∧
    (placed g w false = false ↔ g = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

theorem consequence (g w s : Bool) :
    ((words.drop 3).take 5 = ["ושמו", "כולו", "ושמו", "שלא", "יפזר"]) ∧
    (placed g w s ≠ (g && w) ↔ g = true ∧ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> cases s <;> decide

end Talmud.ThreeReadingsOfThePlacementClause
