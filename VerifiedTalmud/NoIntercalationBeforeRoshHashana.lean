import VerifiedTalmud.Catalog
/-! 7a:12. The first flag says the declaration is made before Rosh HaShana, the second that circumstances press. Before Rosh HaShana it is invalid even under pressure. Only after Rosh HaShana and only when pressed, and even then only Adar is added. -/
namespace Talmud.NoIntercalationBeforeRoshHashana
open Catalog

def words : List String := ["ולעיבורין:", "לעיבורין", "מניסן", "מנינן", "והתניא", "אין", "מעברין", "השנה", "לפני", "ר\"ה", "ואם", "עיברוה", "אינה", "מעוברת", "אבל", "מפני", "הדחק", "מעברין", "אותה", "אחר", "ר\"ה", "מיד", "ואעפ\"כ", "אין", "מעברין", "אלא", "אדר"]

abbrev mayIntercalateNow (beforeRoshHashana pressed : Bool) : Bool := !beforeRoshHashana && pressed

theorem textualCase  :
    ((words.drop 5).take 4 = ["אין", "מעברין", "השנה", "לפני"]) ∧
    (mayIntercalateNow true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 14).take 6 = ["אבל", "מפני", "הדחק", "מעברין", "אותה", "אחר"]) ∧
    (mayIntercalateNow a b = true ↔ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoIntercalationBeforeRoshHashana
