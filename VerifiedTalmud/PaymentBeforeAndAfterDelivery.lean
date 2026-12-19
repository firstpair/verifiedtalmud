import VerifiedTalmud.Catalog
/-! 110a:8–9. For the stated convert without a claimant, use a principal divisible into four units and the additional fifth of the resulting total. Keep the guilt offering for the altar outside this monetary sum. Contrast death in transit with death after payment to the watch. The animal in the former case follows its separate grazing and sale rule. Only the undelivered money passes to the sons. -/
namespace Talmud.PaymentBeforeAndAfterDelivery
open Catalog

def paragraph8 : List String := ["מתני׳", "הגוזל", "את", "הגר", "ונשבע", "לו", "ומת", "הרי", "זה", "משלם", "קרן", "וחומש", "לכהנים", "ואשם", "למזבח", "שנאמר", "(במדבר", "ה,", "ח)", "ואם", "אין", "לאיש", "גואל", "להשיב", "האשם", "אליו", "האשם", "המושב", "לה'", "לכהן", "מלבד", "איל", "הכפורים", "אשר", "יכפר", "בו", "עליו"]
def paragraph9 : List String := ["היה", "מעלה", "את", "הכסף", "ואת", "האשם", "ומת", "הכסף", "ינתן", "לבניו", "והאשם", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "נתן", "הכסף", "לאנשי", "משמר", "ומת", "אין", "היורשין", "יכולין", "להוציא", "מידם", "שנאמר", "(במדבר", "ה,", "י)", "ואיש", "אשר", "יתן", "לכהן", "לו", "יהיה"]

def words : List String := paragraph8 ++ paragraph9
def total (unit : Nat) := 4 * unit + unit
def moneyToHeirs (delivered : Bool) (sumDue : Nat) :=
  if delivered then 0 else sumDue

theorem textualCase (u : Nat) :
    ((words.drop 1).take 6 = ["הגוזל", "את", "הגר", "ונשבע", "לו", "ומת"] ∧
     (words.drop 9).take 6 = ["משלם", "קרן", "וחומש", "לכהנים", "ואשם", "למזבח"]) ∧
    (total u = 5 * u ∧ total u - 4 * u = u) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (u : Nat) :
    ((words.drop 44).take 3 = ["הכסף", "ינתן", "לבניו"] ∧
     (words.drop 52).take 3 = ["ויפלו", "דמיו", "לנדבה"] ∧
     (words.drop 60).take 5 = ["אין", "היורשין", "יכולין", "להוציא", "מידם"]) ∧
    (0 < u → moneyToHeirs true (total u) < moneyToHeirs false (total u)) := by
  refine ⟨by decide, ?_⟩
  simp [moneyToHeirs, total] <;> omega

end Talmud.PaymentBeforeAndAfterDelivery
