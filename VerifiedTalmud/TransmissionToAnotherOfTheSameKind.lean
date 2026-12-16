import VerifiedTalmud.Catalog
/-! 51a:1. In the bird carcass example a person affected through swallowing does not transmit this impurity to another person. Food can transmit to food under the rabbinic rule. Even with the same first transfer the second step can distinguish the routes, so the objection leaves intention to be argued separately. -/
namespace Talmud.TransmissionToAnotherOfTheSameKind
open Catalog

def words : List String := ["בטומאה", "חמורה", "שכן", "אינה", "עושה", "כיוצא", "בה", "תאמר", "בטומאה", "קלה", "שעושה", "כיוצא", "בה"]

abbrev reaches763 (first sameKind : Bool) := first && sameKind

theorem textualCase (f : Bool) :
    ((words.drop 0).take 7 = ["בטומאה", "חמורה", "שכן", "אינה", "עושה", "כיוצא", "בה"]) ∧
    (reaches763 f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 7).take 6 = ["תאמר", "בטומאה", "קלה", "שעושה", "כיוצא", "בה"]) ∧
    (reaches763 f true ≠ reaches763 f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TransmissionToAnotherOfTheSameKind
