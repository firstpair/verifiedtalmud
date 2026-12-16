import VerifiedTalmud.Catalog
/-! 22b:7. Within the argument suppose damage to the animal is no deterrent. The objection then requires absence of a second deterrent too. The answer supplies a distinct reason for fear. This models the reasoning of the passage alone. -/
namespace Talmud.ASecondGroundForDeterrence
open Catalog

def words : List String := ["אי", "הכי", "זכרים", "מנקבות", "לא", "ניזבון", "דחיישינן", "דלמא", "מרבעא", "ליה", "עילוה", "כיון", "דמיגרי", "בה", "מרתתא"]

abbrev concern462 (loss exposure : Bool) := !(loss || exposure)

theorem textualCase (e : Bool) :
    ((words.drop 0).take 6 = ["אי", "הכי", "זכרים", "מנקבות", "לא", "ניזבון"]) ∧
    (concern462 false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 11).take 4 = ["כיון", "דמיגרי", "בה", "מרתתא"]) ∧
    (concern462 d false ≠ concern462 d true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ASecondGroundForDeterrence
