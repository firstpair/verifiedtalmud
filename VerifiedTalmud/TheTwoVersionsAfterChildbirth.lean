import VerifiedTalmud.Catalog
/-! 129a:1. Read the opening fragment with 128b and the next paragraph. In the absence of a request both reports of Shmuel yield the same decision at either stage. Compare Rav Ashi’s version with Mar Zutra’s adjacent version as textual reports. The divergence requires both closure and an affirmative request. -/
namespace Talmud.TheTwoVersionsAfterChildbirth
open Catalog

def words : List String := ["צריכה", "אני", "בין", "לא", "אמרה", "צריכה", "אני", "אין", "מחללין", "עליה", "את", "השבת"]

abbrev ashi260 (stillOpen : Bool) := stillOpen
abbrev zutra260 (stillOpen request : Bool) := stillOpen || request

theorem textualCase (o : Bool) :
    ((words.drop 2).take 10 = ["בין", "לא", "אמרה", "צריכה", "אני", "אין", "מחללין", "עליה", "את", "השבת"]) ∧
    (ashi260 o = zutra260 o false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o r : Bool) :
    ((words.drop 0).take 7 = ["צריכה", "אני", "בין", "לא", "אמרה", "צריכה", "אני"]) ∧
    (ashi260 o ≠ zutra260 o r ↔ o = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.TheTwoVersionsAfterChildbirth
