import VerifiedTalmud.Catalog
/-! 49a:10–11. v is the principal in units divisible by five. Convicted by witnesses he pays double; confessing of his own accord he pays the principal and a fifth and brings a guilt offering. For an ox the payment is fivefold, which exceeds the double payment for theft alone whenever the ox has any value. If he admitted the theft before witnesses arrived he pays only the principal. -/
namespace Talmud.OxStolenAndDeniedInTheMarket
open Catalog

def paragraph10 : List String := ["היכן", "שורי", "ואמר", "לו", "נגנב", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שגנבו", "משלם", "תשלומי", "כפל", "הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]
def paragraph11 : List String := ["אמר", "לאחד", "בשוק", "היכן", "שורי", "שגנבת", "הוא", "אומר", "לא", "גנבתי", "והעדים", "מעידים", "אותו", "שגנבו", "משלם", "תשלומי", "כפל", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "ראה", "עדים", "שממשמשין", "ובאין", "אמר", "גנבתי", "אבל", "לא", "טבחתי", "ולא", "מכרתי", "אינו", "משלם", "אלא", "קרן"]

def words : List String := paragraph10 ++ paragraph11
abbrev doublePay (v : Nat) : Nat := 2 * v
abbrev confessPay (v : Nat) : Nat := v + v / 5
abbrev slaughterPay (v : Nat) : Nat := 5 * v

theorem textualCase (v : Nat) :
    ((words.drop 16).take 6 = ["הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]) ∧
    (doublePay v = v + v ∧ confessPay (5 * v) = 6 * v) := by
  refine ⟨by decide, ?_⟩
  unfold doublePay confessPay
  omega

theorem consequence (v : Nat) :
    ((words.drop 39).take 6 = ["טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (slaughterPay v = doublePay v + 3 * v ∧ (v > 0 → slaughterPay v > doublePay v)) := by
  refine ⟨by decide, ?_⟩
  unfold slaughterPay doublePay
  omega

end Talmud.OxStolenAndDeniedInTheMarket
