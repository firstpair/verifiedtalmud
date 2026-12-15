import VerifiedTalmud.Catalog
/-! 65b:14–15. Compare the bases for payment without a multiplier. Leave acquisition through change as the disputed premise. On the reply’s premise the theft concerned the young animal. Measure the later increase in whole units. -/
namespace Talmud.TheCalfAndTheLaterBull
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "ואלא", "מאי", "שינוי", "לא", "קני", "אמאי", "משלם", "כעין", "שגנב", "לשלם", "כי", "השתא"]
def paragraph15 : List String := ["אמר", "ליה", "כי", "השתא", "היינו", "טעמא", "דלא", "משלם", "משום", "דא\"ל", "תורא", "גנבי", "ממך", "דיכרא", "גנבי", "ממך", "א\"ל", "רחמנא", "ניצלן", "מהאי", "דעתא", "אמר", "ליה", "אדרבה", "רחמנא", "ניצלן", "מדעתא", "דידך:"]

def words : List String := paragraph14 ++ paragraph15
abbrev value (now : Bool) (early late : Nat) := if now then late else early

theorem textualCase (e l : Nat) :
    ((words.drop 4).take 10 = ["שינוי", "לא", "קני", "אמאי", "משלם", "כעין", "שגנב", "לשלם", "כי", "השתא"]) ∧
    (value true e l ≠ value false e l ↔ e ≠ l) := by
  refine ⟨by decide, ?_⟩
  simp [value, ne_comm]

theorem consequence (e gain : Nat) :
    ((words.drop 24).take 6 = ["תורא", "גנבי", "ממך", "דיכרא", "גנבי", "ממך"]) ∧
    (value false e (e + gain) + gain = e + gain) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheCalfAndTheLaterBull
