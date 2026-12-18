import VerifiedTalmud.Catalog
/-! 87b:11–12. Use support at the table as the passage’s evidence for disposition. Compare a personal loss with an outside payment that costs the father nothing. Within the two responses described, the supporting father insists only when he bears a loss. -/
namespace Talmud.AClaimOnCompensationFromElsewhere
open Catalog

def paragraph11 : List String := ["והא", "התם", "דאית", "לה", "צערא", "דגופא", "ומעלמא", "קאתי", "לה", "וקא", "קפיד", "דקתני", "ולא", "עוד", "אלא", "(אפילו)", "אחרים", "שחבלו", "בה", "חייבין", "ליתן", "לאביה"]
def paragraph12 : List String := ["אמרי", "התם", "דגברא", "קפדנא", "הוא", "דהא", "אין", "סמוכין", "על", "שלחנו", "אפילו", "במידי", "דאתי", "להו", "מעלמא", "קפיד", "הכא", "דלאו", "גברא", "קפדנא", "הוא", "דהא", "סמוכין", "על", "שלחנו", "כי", "קא", "קפיד", "במידי", "דקא", "חסר", "ליה", "במידי", "דאתי", "להו", "מעלמא", "לא", "קפיד"]

def words : List String := paragraph11 ++ paragraph12
abbrev insists1927 (supported loss : Bool) := !supported || loss

theorem textualCase (l : Bool) :
    ((words.drop 27).take 5 = ["דהא", "אין", "סמוכין", "על", "שלחנו"] ∧
     (words.drop 32).take 6 = ["אפילו", "במידי", "דאתי", "להו", "מעלמא", "קפיד"]) ∧
    (insists1927 false l ≠ insists1927 true l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s l : Bool) :
    ((words.drop 50).take 10 = ["במידי", "דקא", "חסר", "ליה", "במידי", "דאתי", "להו", "מעלמא", "לא", "קפיד"]) ∧
    (insists1927 s l = false ↔ s = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.AClaimOnCompensationFromElsewhere
