import VerifiedTalmud.Catalog
/-! 51b:23–25. Count recitations over the same period. Consider the additional argument for placing wine first. The inference from the heavenly voice needs both its prior occurrence and acceptance of its authority. Keep the two datings open. -/
namespace Talmud.FrequencyAndThePriorityOfWine
open Catalog

def paragraph23 : List String := ["מאי", "דבר", "אחר", "וכי", "תימא", "התם", "תרתי", "והכא", "חדא", "הכא", "נמי", "תרתי", "נינהו", "ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה", "תדיר", "ושאינו", "תדיר", "תדיר", "קודם"]
def paragraph24 : List String := ["והלכה", "כדברי", "ב\"ה", "פשיטא", "דהא", "נפקא", "בת", "קול"]
def paragraph25 : List String := ["איבעית", "אימא", "קודם", "בת", "קול", "ואיבעית", "אימא", "לאחר", "בת", "קול"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev precedes (wine day : Nat) := day < wine
abbrev alreadyKnown (afterVoice followsVoice : Bool) := afterVoice && followsVoice

theorem textualCase (w d k : Nat) :
    ((words.drop 13).take 7 = ["ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה"] ∧
     (words.drop 20).take 5 = ["תדיר", "ושאינו", "תדיר", "תדיר", "קודם"]) ∧
    (precedes (w+k) (d+k) ↔ precedes w d) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

theorem consequence (a f : Bool) :
    ((words.drop 28).take 5 = ["פשיטא", "דהא", "נפקא", "בת", "קול"] ∧
     (words.drop 33).take 10 = ["איבעית", "אימא", "קודם", "בת", "קול", "ואיבעית", "אימא", "לאחר", "בת", "קול"]) ∧
    (alreadyKnown a f = false ↔ a = false ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

end Talmud.FrequencyAndThePriorityOfWine
