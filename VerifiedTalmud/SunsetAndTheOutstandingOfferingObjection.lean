import VerifiedTalmud.Catalog
/-! 74b:12. Formalize the objection only. Assume the other purification steps are complete. Hold fixed whether the person needs an offering and whether sunset has passed. -/
namespace Talmud.SunsetAndTheOutstandingOfferingObjection
open Catalog

def words : List String := ["ואכתי", "הני", "מילי", "היכא", "דלאו", "בר", "כפרה", "אבל", "היכא", "דבר", "כפרה", "עד", "דמייתי", "כפרה"]

abbrev proposed (sunset needs brought : Bool) := sunset && (!needs || brought)

theorem textualCase (n b : Bool) :
    ((words.drop 3).take 4 = ["היכא", "דלאו", "בר", "כפרה"] ∧
     (words.drop 7).take 7 = ["אבל", "היכא", "דבר", "כפרה", "עד", "דמייתי", "כפרה"]) ∧
    (proposed true n b = false ↔ n = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (s n : Bool) :
    ((words.drop 7).take 7 = ["אבל", "היכא", "דבר", "כפרה", "עד", "דמייתי", "כפרה"]) ∧
    (proposed s n true ≠ proposed s n false ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.SunsetAndTheOutstandingOfferingObjection
