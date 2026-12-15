import VerifiedTalmud.Catalog
/-! 53b:25. Fix the reciter as in the question. Compare possible rules for responding to a partially heard blessing. Assume for this objection that discharge requires full hearing and a response. Do not settle the following discussion. -/
namespace Talmud.AnsweringAndDischargingABlessing
open Catalog

def words : List String := ["למימרא", "דישראל", "אע\"ג", "דלא", "שמע", "כולה", "ברכה", "עונה", "וכי", "לא", "שמע", "היכי", "נפיק"]

abbrev mayAnswer (whole allowPartial : Bool) := whole || allowPartial
abbrev fulfilled (whole answer : Bool) := whole && answer

theorem textualCase (h : Bool) :
    ((words.drop 0).take 8 = ["למימרא", "דישראל", "אע\"ג", "דלא", "שמע", "כולה", "ברכה", "עונה"]) ∧
    (mayAnswer h true ≠ mayAnswer h false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h p : Bool) :
    ((words.drop 8).take 5 = ["וכי", "לא", "שמע", "היכי", "נפיק"]) ∧
    (mayAnswer h p = true ∧ fulfilled h true = false ↔ h = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.AnsweringAndDischargingABlessing
