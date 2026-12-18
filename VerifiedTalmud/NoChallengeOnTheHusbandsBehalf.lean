import VerifiedTalmud.Catalog
import VerifiedTalmud.RatificationAfterOmittedDeclaration
/-! 5b:1. Use the preceding model at 5a:14–17 for the omitted declaration. The court declines to initiate a challenge on the husband’s behalf. All three earlier conditions are still required. Hold the preceding conditions fixed as satisfied. A challenge means that the case is contested, leaving the outcome of a contested hearing open. -/
namespace Talmud.NoChallengeOnTheHusbandsBehalf
open Catalog

def words : List String := ["טעמא", "מאי", "דילמא", "אתי", "בעל", "מערער", "ופסיל", "ליה", "השתא", "בעל", "לא", "קא", "מערער", "אנן", "ניקום", "ונערער", "עלה"]

abbrev retained1653 := Talmud.RatificationAfterOmittedDeclaration.retained
abbrev undisturbed1653 (signed learned remarried husband court : Bool) := retained1653 signed learned remarried && !husband && !court

theorem textualCase (s l m : Bool) :
    ((words.drop 8).take 9 = ["השתא", "בעל", "לא", "קא", "מערער", "אנן", "ניקום", "ונערער", "עלה"]) ∧
    (undisturbed1653 s l m false false = retained1653 s l m) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> cases m <;> decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 8 = ["טעמא", "מאי", "דילמא", "אתי", "בעל", "מערער", "ופסיל", "ליה"]) ∧
    (undisturbed1653 true true true h false ≠ undisturbed1653 true true true h true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NoChallengeOnTheHusbandsBehalf
