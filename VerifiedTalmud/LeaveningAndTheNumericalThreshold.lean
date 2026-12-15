import VerifiedTalmud.Catalog
/-! 99b:2–5. Separate actual leavening capacity from numerical sufficiency for wheat in wheat. Compare 100 and 101 on the same scale per unit. The unanswered question about leavening remains separate. -/
namespace Talmud.LeaveningAndTheNumericalThreshold
open Catalog

def paragraph2 : List String := ["והא", "מדרישא", "במאה", "הוי", "סיפא", "בששים", "דקתני", "רישא", "להחמיר", "מין", "ומינו", "כיצד", "שאור", "של", "חטין", "שנפל", "לעיסת", "חטין", "ויש", "בו", "כדי", "לחמץ", "בין", "יש", "בו", "כדי", "להעלות", "במאה", "ואחד", "בין", "אין", "בו", "כדי", "להעלות", "במאה", "ואחד", "אסור"]
def paragraph3 : List String := ["אין", "בו", "להעלות", "במאה", "ואחד", "בין", "שיש", "בו", "כדי", "לחמץ", "בין", "אין", "בו", "כדי", "לחמץ", "אסור", "רישא", "וסיפא", "במאה"]
def paragraph4 : List String := ["לא", "רישא", "במאה", "וחד", "וסיפא", "במאה"]
def paragraph5 : List String := ["וכי", "יש", "בו", "כדי", "לחמץ", "במאה", "וחד", "אמאי", "לא", "בטיל", "אישתיק"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev forbiddenDough (enough leavens : Bool) := !enough || leavens
abbrev reachesRatio (amount threshold : Nat) := threshold ≤ amount

theorem textualCase (e l : Bool) :
    ((words.drop 18).take 19 = ["ויש", "בו", "כדי", "לחמץ", "בין", "יש", "בו", "כדי", "להעלות", "במאה", "ואחד", "בין", "אין", "בו", "כדי", "להעלות", "במאה", "ואחד", "אסור"] ∧
     (words.drop 47).take 6 = ["בין", "אין", "בו", "כדי", "לחמץ", "אסור"]) ∧
    (forbiddenDough e l = false ↔ e = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence (n : Nat) :
    ((words.drop 57).take 5 = ["רישא", "במאה", "וחד", "וסיפא", "במאה"] ∧
     (words.drop 62).take 11 = ["וכי", "יש", "בו", "כדי", "לחמץ", "במאה", "וחד", "אמאי", "לא", "בטיל", "אישתיק"]) ∧
    (reachesRatio n 100 ∧ ¬ reachesRatio n 101 ↔ n = 100) := by
  refine ⟨by decide, ?_⟩
  unfold reachesRatio
  omega

end Talmud.LeaveningAndTheNumericalThreshold
