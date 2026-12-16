import VerifiedTalmud.Catalog
/-! 32b:11. The other cases have karet, while misuse has the distinct sanction identified here. Each has a feature the other lacks, blocking the proposed inference. For an otherwise qualifying misuse, through error excludes a deliberate act from this offering obligation. -/
namespace Talmud.TheRejectedInferenceForIntentionalMisuse
open Catalog

def words : List String := ["לא", "אם", "אמרת", "בשאר", "מצות", "שכן", "לא", "חייב", "בהן", "מיתה", "תאמר", "במעילה", "שחייב", "בה", "מיתה", "ת\"ל", "בשגגה", "פרט", "למזיד"]

abbrev severity776 (karet heavenlyDeath : Bool) := (karet, heavenlyDeath)
abbrev offering776 (misuse unwitting : Bool) := misuse && unwitting

theorem textualCase  :
    ((words.drop 0).take 15 = ["לא", "אם", "אמרת", "בשאר", "מצות", "שכן", "לא", "חייב", "בהן", "מיתה", "תאמר", "במעילה", "שחייב", "בה", "מיתה"]) ∧
    ((severity776 true false).1 ≠ (severity776 false true).1 ∧ (severity776 false true).2 = true ∧ (severity776 true false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 15).take 4 = ["ת\"ל", "בשגגה", "פרט", "למזיד"]) ∧
    (offering776 true u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheRejectedInferenceForIntentionalMisuse
