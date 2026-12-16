import VerifiedTalmud.Catalog
/-! 77a:15. Model only the challenge. If the husband acquires the relevant right whenever the wife acquires it, acquisition alone cannot show exclusivity. Assume she acquires the right. The transfer premise would have to be inapplicable. No resolution is supplied in this clause. -/
namespace Talmud.TheCourtyardAcquisitionObjection
open Catalog

def words : List String := ["חצרה", "מה", "שקנתה", "אשה", "קנה", "בעלה"]

abbrev transferred106 (acquired applies : Bool) := acquired && applies
abbrev exclusive106 (acquired applies : Bool) := acquired && !transferred106 acquired applies

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["חצרה", "מה", "שקנתה", "אשה", "קנה", "בעלה"]) ∧
    (exclusive106 a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 1).take 5 = ["מה", "שקנתה", "אשה", "קנה", "בעלה"]) ∧
    (exclusive106 true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheCourtyardAcquisitionObjection
