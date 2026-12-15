import VerifiedTalmud.Catalog
/-! 7b:22. Hold the relevant parties fixed. The alternative treats a favorable hour for the wrongdoer as an exception to the proposed protection. Removing the barrier allows either outcome. The reply introduces a distinction without predicting what must occur. -/
namespace Talmud.TheAlternativeOfAFavorableHour
open Catalog

def words : List String := ["ואב\"א", "שעה", "משחקת", "לו", "שאני:"]

abbrev compatible77 (exception hour harm : Bool) := harm = true → (exception && hour) = true

theorem textualCase (h : Bool) :
    ((words.drop 0).take 5 = ["ואב\"א", "שעה", "משחקת", "לו", "שאני:"]) ∧
    (compatible77 true h true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 1).take 4 = ["שעה", "משחקת", "לו", "שאני:"]) ∧
    (compatible77 true true true ∧ compatible77 true true false ∧ ¬ compatible77 false true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAlternativeOfAFavorableHour
