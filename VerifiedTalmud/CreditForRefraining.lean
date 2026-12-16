import VerifiedTalmud.Catalog
/-! 23b:1. The flag for abstention denotes refraining from the transgression in question. The comparison concerns receiving credit, without quantifying reward. The two grounds are sufficient within this illustration. Other possible grounds are outside its scope. -/
namespace Talmud.CreditForRefraining
open Catalog

def words : List String := ["(ויקרא", "יח,", "ה)", "אשר", "יעשה", "אותם", "האדם", "וחי", "בהם", "הא", "כל", "היושב", "ולא", "עבר", "עבירה", "נותנין", "לו", "שכר", "כעושה", "מצוה"]

abbrev credited688 (performed abstained : Bool) := performed || abstained

theorem textualCase  :
    ((words.drop 9).take 11 = ["הא", "כל", "היושב", "ולא", "עבר", "עבירה", "נותנין", "לו", "שכר", "כעושה", "מצוה"]) ∧
    (credited688 false true = credited688 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p a : Bool) :
    ((words.drop 15).take 5 = ["נותנין", "לו", "שכר", "כעושה", "מצוה"]) ∧
    (credited688 p a ≠ p ↔ p = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.CreditForRefraining
