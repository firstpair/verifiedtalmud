import VerifiedTalmud.Catalog
/-! 42a:4. Compare only the rationale for exemption considered here, holding the other circumstances fixed. The suggestion would withhold the exemption when the commandment was not performed. The passage rejects that limitation in the case at hand. -/
namespace Talmud.ErrorWhilePursuingACommandment
open Catalog

def words : List String := ["מהו", "דתימא", "התם", "הוא", "דטעה", "בדבר", "מצוה", "פטור", "היינו", "דעבד", "מצוה", "אבל", "הכא", "דטעה", "בדבר", "מצוה", "ולא", "עבד", "מצוה", "אימא", "לא", "קא", "משמע", "לן"]

abbrev proposed66 (mistake completed : Bool) := mistake && completed
abbrev taught66 (mistake : Bool) := mistake

theorem textualCase (m : Bool) :
    ((words.drop 4).take 7 = ["דטעה", "בדבר", "מצוה", "פטור", "היינו", "דעבד", "מצוה"]) ∧
    (proposed66 m true = taught66 m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m c : Bool) :
    ((words.drop 13).take 11 = ["דטעה", "בדבר", "מצוה", "ולא", "עבד", "מצוה", "אימא", "לא", "קא", "משמע", "לן"]) ∧
    ((proposed66 m c ≠ taught66 m) ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.ErrorWhilePursuingACommandment
