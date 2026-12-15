import VerifiedTalmud.Catalog
/-! 14b:6–7. The flags mark that “deliver” works like “acquire” and that the recipient was not found because he died. One baraita returns it to the sender, the other gives it to the recipient’s heirs. One Sage holds that “deliver” is like “acquire”, so the recipient acquired at once and his heirs take it; the other holds it is not. -/
namespace Talmud.DeliverAHundredToSoAndSo
open Catalog

def paragraph6 : List String := ["הולך", "מנה", "לפלוני", "והלך", "ובקשו", "ולא", "מצאו", "תני", "חדא", "יחזרו", "למשלח", "ותניא", "אידך", "ליורשי", "מי", "שנשתלחו", "לו"]
def paragraph7 : List String := ["לימא", "בהא", "קמיפלגי", "דמר", "סבר", "הולך", "כזכי", "ומ\"ס", "הולך", "לאו", "כזכי"]

def words : List String := paragraph6 ++ paragraph7
abbrev returnsToSender (deliverLikeAcquire : Bool) (recipientDied : Bool) : Bool := !deliverLikeAcquire && recipientDied

theorem textualCase (x : Bool) :
    ((words.drop 7).take 10 = ["תני", "חדא", "יחזרו", "למשלח", "ותניא", "אידך", "ליורשי", "מי", "שנשתלחו", "לו"]) ∧
    (returnsToSender false true = true ∧ returnsToSender true true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Bool) :
    ((words.drop 20).take 4 = ["דמר", "סבר", "הולך", "כזכי"]) ∧
    (returnsToSender true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeliverAHundredToSoAndSo
