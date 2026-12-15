import VerifiedTalmud.Catalog
/-! 116a:1. A substantive distinction concerns leniency or stringency. A merely incidental difference has a separate flag. The two-source comparison admits even a minor distinction. -/
namespace Talmud.TheThresholdForRefutingAnInference
open Catalog

def words : List String := ["חדא", "מחדא", "קולא", "וחומרא", "פרכינן", "כל", "דהו", "לא", "פרכינן", "חדא", "מתרתי", "אפילו", "כל", "דהו", "פרכינן"]

abbrev refutes56 (twoSources substantive incidental : Bool) := substantive || (twoSources && incidental)

theorem textualCase (s i : Bool) :
    ((words.drop 0).take 9 = ["חדא", "מחדא", "קולא", "וחומרא", "פרכינן", "כל", "דהו", "לא", "פרכינן"]) ∧
    (refutes56 false s i = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i : Bool) :
    ((words.drop 9).take 6 = ["חדא", "מתרתי", "אפילו", "כל", "דהו", "פרכינן"]) ∧
    (refutes56 true s i ≠ refutes56 false s i ↔ s = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.TheThresholdForRefutingAnInference
