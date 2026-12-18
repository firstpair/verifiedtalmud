import VerifiedTalmud.Catalog
/-! 28b:4–6. Track two proposed explanations for why the restriction is visible. In the single case another brother abstains. In the double case the brothers provide reciprocal evidence. Treat the two explanations as independent premises and ask what is needed for the two permissions together. -/
namespace Talmud.WhyBothCasesOfTheSistersAreNeeded
open Catalog

def paragraph4 : List String := ["היתה", "אחת", "מהן", "כו':", "הא", "תו", "ל\"ל", "היינו", "הך", "מה", "לי", "לחד", "מה", "לי", "לתרי"]
def paragraph5 : List String := ["צריכא", "דאי", "אשמועינן", "התם", "משום", "דאיכא", "שני", "דמוכח", "אבל", "הכא", "דליכא", "שני", "דקא", "מוכח", "אימא", "לא"]
def paragraph6 : List String := ["ואי", "אשמועינן", "הכא", "אדרבה", "תרווייהו", "מוכחי", "אהדדי", "אבל", "אידך", "לא", "צריכא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev justified1876 (two abstention reciprocal : Bool) := if two then reciprocal else abstention

theorem textualCase (a r : Bool) :
    ((words.drop 9).take 6 = ["מה", "לי", "לחד", "מה", "לי", "לתרי"] ∧
     (words.drop 19).take 4 = ["משום", "דאיכא", "שני", "דמוכח"] ∧
     (words.drop 35).take 3 = ["תרווייהו", "מוכחי", "אהדדי"]) ∧
    (justified1876 true a r ≠ justified1876 false a r ↔ a ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 23).take 8 = ["אבל", "הכא", "דליכא", "שני", "דקא", "מוכח", "אימא", "לא"] ∧
     (words.drop 38).take 4 = ["אבל", "אידך", "לא", "צריכא:"]) ∧
    ((justified1876 true a r = true ∧ justified1876 false a r = true) ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.WhyBothCasesOfTheSistersAreNeeded
