import VerifiedTalmud.Catalog
/-! 80a:7–8. The first flag marks that the husband actually handed his wife the bill of divorce, the second that she remarried. The scribe gave the bill to the wife and the receipt to the husband, and they handed them to each other, so the husband handed her only the receipt; if she remarried she must leave both men. The flags are as before. The bill coming out of the husband’s possession shows he never handed it over, so whether she must leave depends only on whether she remarried. -/
namespace Talmud.TheScribeSwappedTheBillAndTheReceipt
open Catalog

def paragraph7 : List String := ["כתב", "סופר", "גט", "לאיש", "ושובר", "לאשה", "וטעה", "ונתן", "גט", "לאשה", "ושובר", "לאיש", "ונתנו", "זה", "לזה"]
def paragraph8 : List String := ["ולאחר", "זמן", "הרי", "הגט", "יוצא", "מיד", "האיש", "ושובר", "מיד", "האשה", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustLeaveBoth (husbandGaveBill remarried : Bool) : Bool := !husbandGaveBill && remarried

theorem textualCase (r : Bool) :
    ((words.drop 6).take 9 = ["וטעה", "ונתן", "גט", "לאשה", "ושובר", "לאיש", "ונתנו", "זה", "לזה"]) ∧
    (mustLeaveBoth false true = true ∧ mustLeaveBoth true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 17).take 8 = ["הרי", "הגט", "יוצא", "מיד", "האיש", "ושובר", "מיד", "האשה"]) ∧
    (mustLeaveBoth false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheScribeSwappedTheBillAndTheReceipt
