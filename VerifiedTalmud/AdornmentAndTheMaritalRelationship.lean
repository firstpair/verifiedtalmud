import VerifiedTalmud.Catalog
/-! 71b:1. The reply invokes the separate ground of matters between the spouses. The model tracks availability of either argument. It adds a ground precisely when the affliction argument was unavailable. -/
namespace Talmud.AdornmentAndTheMaritalRelationship
open Catalog

def words : List String := ["בבגדי", "צבעונין", "הכא", "במאי", "עסקינן", "בדברים", "שבינו", "לבינה"]

abbrev grounds429 (affliction shared : Bool) := affliction || shared

theorem textualCase  :
    ((words.drop 0).take 2 = ["בבגדי", "צבעונין"] ∧
     (words.drop 2).take 6 = ["הכא", "במאי", "עסקינן", "בדברים", "שבינו", "לבינה"]) ∧
    (grounds429 false true = true ∧ grounds429 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 5).take 3 = ["בדברים", "שבינו", "לבינה"]) ∧
    (grounds429 a true ≠ grounds429 a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AdornmentAndTheMaritalRelationship
