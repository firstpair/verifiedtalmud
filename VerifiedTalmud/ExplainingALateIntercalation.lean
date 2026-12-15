import VerifiedTalmud.Catalog
/-! 12b:14. Require awareness of the calculation and the belief that it remained unsettled until now. Model the explanation alone. Vary whether the public thinks the calculation was already complete. -/
namespace Talmud.ExplainingALateIntercalation
open Catalog

def words : List String := ["אמר", "ליה", "מידע", "ידיעי", "דשתא", "מעברתא", "בחושבנא", "תליא", "מילתא", "אמרי", "חושבנא", "הוא", "דלא", "סליק", "להו", "לרבנן", "עד", "השתא"]

abbrev explanation (knows pending : Bool) := knows && pending

theorem textualCase (k p : Bool) :
    ((words.drop 2).take 7 = ["מידע", "ידיעי", "דשתא", "מעברתא", "בחושבנא", "תליא", "מילתא"] ∧
     (words.drop 10).take 8 = ["חושבנא", "הוא", "דלא", "סליק", "להו", "לרבנן", "עד", "השתא"]) ∧
    (explanation k p = true ↔ k = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 10).take 8 = ["חושבנא", "הוא", "דלא", "סליק", "להו", "לרבנן", "עד", "השתא"]) ∧
    (explanation true p = p ∧ explanation false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ExplainingALateIntercalation
