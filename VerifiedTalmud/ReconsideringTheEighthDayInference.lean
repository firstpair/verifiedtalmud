import VerifiedTalmud.Catalog
/-! 132b:1–2. The ranking flag packages the disputed comparison with leprosy. Hold the service precedent fixed. For timely eighth-day circumcision, the final reading supplies an independent basis even if personal unfitness explains the precedent. -/
namespace Talmud.ReconsideringTheEighthDayInference
open Catalog

def paragraph1 : List String := ["ועבודה", "דוחה", "את", "השבת", "מילה", "דוחה", "אותה", "שבת", "שנדחית", "מפני", "העבודה", "אינו", "דין", "שתהא", "מילה", "דוחה", "אותה"]
def paragraph2 : List String := ["ומאי", "או", "אינו", "דקאמר", "הדר", "אמר", "וממאי", "דצרעת", "חמורה", "דילמא", "שבת", "חמורה", "שכן", "יש", "בה", "עונשין", "ואזהרות", "הרבה", "(אי", "נמי)", "וממאי", "משום", "דחמירא", "צרעת", "היא", "דילמא", "משום", "גברא", "הוא", "דלא", "חזי", "ומה", "אני", "מקיים", "שמיני", "ימול", "חוץ", "משבת", "תלמוד", "לומר", "ביום", "אפילו", "בשבת:"]

def words : List String := paragraph1 ++ paragraph2
abbrev inferred (ranking service : Bool) := ranking && service
abbrev established (explicitDay ranking service : Bool) := explicitDay || inferred ranking service

theorem textualCase (r : Bool) :
    ((words.drop 0).take 4 = ["ועבודה", "דוחה", "את", "השבת"] ∧
     (words.drop 23).take 6 = ["וממאי", "דצרעת", "חמורה", "דילמא", "שבת", "חמורה"]) ∧
    (inferred r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r s : Bool) :
    ((words.drop 42).take 6 = ["דילמא", "משום", "גברא", "הוא", "דלא", "חזי"] ∧
     (words.drop 55).take 5 = ["תלמוד", "לומר", "ביום", "אפילו", "בשבת:"]) ∧
    (established true r s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.ReconsideringTheEighthDayInference
