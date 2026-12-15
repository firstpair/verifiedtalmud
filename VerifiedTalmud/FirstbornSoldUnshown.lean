import VerifiedTalmud.Catalog
/-! 37a:6–7. The first flag marks meat forbidden for benefit, as an unshown firstborn is, the second that it was already eaten; for forbidden meat he refunds even what was eaten, while for a tereifa only the uneaten part is refunded. They pay the seller the value of a tereifa, and the seller refunds the rest of the price; the refund and the tereifa value together make up the price paid. -/
namespace Talmud.FirstbornSoldUnshown
open Catalog

def paragraph6 : List String := ["מתני׳", "השוחט", "את", "הבכור", "ונודע", "שלא", "הראהו", "מה", "שאכלו", "אכלו", "ויחזיר", "להם", "הדמים", "ומה", "שלא", "אכלו", "הבשר", "יקבר", "ויחזיר", "את", "הדמים"]
def paragraph7 : List String := ["וכן", "השוחט", "את", "הפרה", "ומכרה", "ונודע", "שהיא", "טרפה", "מה", "שאכלו", "אכלו", "ומה", "שלא", "אכלו", "הם", "יחזירו", "לו", "את", "הבשר", "והוא", "יחזיר", "להם", "את", "הדמים", "מכרוהו", "לעובד", "כוכבים", "או", "הטילוהו", "לכלבים", "ישלמו", "דמי", "טרפה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev refundOwed (meatForbidden alreadyEaten : Bool) := meatForbidden || !alreadyEaten
abbrev treifaRefund (price treifaValue : Nat) := price - treifaValue

theorem textualCase (e : Bool) :
    ((words.drop 7).take 6 = ["מה", "שאכלו", "אכלו", "ויחזיר", "להם", "הדמים"]) ∧
    (refundOwed true e = true ∧ refundOwed false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p v : Nat) :
    ((words.drop 46).take 7 = ["לעובד", "כוכבים", "או", "הטילוהו", "לכלבים", "ישלמו", "דמי"]) ∧
    (v ≤ p → treifaRefund p v + v = p) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold treifaRefund; omega

end Talmud.FirstbornSoldUnshown
