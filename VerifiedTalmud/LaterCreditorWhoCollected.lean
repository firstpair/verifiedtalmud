import VerifiedTalmud.Catalog
/-! 34a:1–2. The first flag marks that the creditor seized it first, the second that the damage came before the debt. Even if the damage came first, the creditor who seized it comes first. The first flag marks that he collected, the second an earlier creditor left unpaid. The Gemara answers that what he collected stands; the ox case differs because the injured party is paid from the ox itself. -/
namespace Talmud.LaterCreditorWhoCollected
open Catalog

def paragraph1 : List String := ["ואפילו", "הזיק", "עד", "שלא", "חב", "בעל", "חוב", "קדים", "ש\"מ", "ב\"ח", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "לא", "גבה"]
def paragraph2 : List String := ["לא", "לעולם", "אימא", "לך", "מה", "שגבה", "גבה", "ושאני", "התם", "דא\"ל", "אילו", "גבך", "הוה", "לא", "מינך", "הוה", "גבי", "ליה", "דהאי", "תורא", "דאזקן", "מיניה", "משתלמנא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev creditorFirst (seizedFirst damageEarlier : Bool) : Bool := seizedFirst || !damageEarlier
abbrev stands (collected earlierUnpaid : Bool) : Bool := collected || earlierUnpaid

theorem textualCase (d : Bool) :
    ((words.drop 0).take 8 = ["ואפילו", "הזיק", "עד", "שלא", "חב", "בעל", "חוב", "קדים"]) ∧
    (creditorFirst true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    ((words.drop 18).take 6 = ["לעולם", "אימא", "לך", "מה", "שגבה", "גבה"]) ∧
    (stands true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LaterCreditorWhoCollected
