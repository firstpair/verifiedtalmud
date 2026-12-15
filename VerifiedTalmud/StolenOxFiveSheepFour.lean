import VerifiedTalmud.Catalog
/-! 67b:16. The flag marks an ox rather than a sheep. Five cattle for an ox and four sheep for a sheep. The first flag marks an ox or sheep, the second that it was slaughtered or sold. The superfluous “ox” and “sheep” limit the payment to them. -/
namespace Talmud.StolenOxFiveSheepFour
open Catalog

def words : List String := ["אלא", "שור", "דסיפא", "ושה", "דרישא", "מייתר", "דניכתוב", "רחמנא", "כי", "יגנב", "איש", "שור", "וטבחו", "ומכרו", "חמשה", "בקר", "ישלם", "תחתיו", "וארבע", "צאן", "תחת", "השה", "שור", "דסיפא", "ושה", "דרישא", "למה", "לי", "שמע", "מינה", "שור", "ושה", "אין", "מידי", "אחרינא", "לא:"]

abbrev multiplePayment (isOx : Bool) : Nat := if isOx then 5 else 4
abbrev paysMultiple (oxOrSheep slaughteredOrSold : Bool) : Bool := oxOrSheep && slaughteredOrSold

theorem textualCase  :
    ((words.drop 14).take 8 = ["חמשה", "בקר", "ישלם", "תחתיו", "וארבע", "צאן", "תחת", "השה"]) ∧
    (multiplePayment true = 5 ∧ multiplePayment false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 30).take 5 = ["שור", "ושה", "אין", "מידי", "אחרינא"]) ∧
    (paysMultiple false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StolenOxFiveSheepFour
