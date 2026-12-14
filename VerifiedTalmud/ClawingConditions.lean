import VerifiedTalmud.Catalog
/-! 53a:8–9. The four flags record the foreleg, the claw, intent, and a living predator. Each exclusion in the text removes one alternative. The venom is released when the claw is pulled out, not when it strikes. A paw cut off before that never withdraws. -/
namespace Talmud.ClawingConditions
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "נקטינן", "אין", "דרוסה", "אלא", "ביד", "לאפוקי", "רגל", "דלא", "אין", "דרוסה", "אלא", "בצפורן", "לאפוקי", "שן", "דלא", "אין", "דרוסה", "אלא", "מדעת", "לאפוקי", "שלא", "מדעת", "דלא", "אין", "דרוסה", "אלא", "מחיים", "לאפוקי", "לאחר", "מיתה", "דלא"]
def paragraph9 : List String := ["אמרי", "השתא", "שלא", "מדעת", "אמרת", "לא", "לאחר", "מיתה", "מיבעיא", "לא", "צריכא", "דדריס", "ופסקוה", "לידיה", "מהו", "דתימא", "בהדי", "דדריס", "שדי", "זיהריה", "קמ\"ל", "בהדי", "דשליף", "שדי", "זיהריה"]

def words : List String := paragraph8 ++ paragraph9
abbrev clawing (foreleg claw intent alive : Bool) := foreleg && claw && intent && alive
abbrev venom (struck withdrew : Bool) := struck && withdrew

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f c i a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["אין", "דרוסה", "אלא", "ביד", "לאפוקי", "רגל", "דלא"] ∧
     (words.drop 25).take 8 = ["אין", "דרוסה", "אלא", "מחיים", "לאפוקי", "לאחר", "מיתה", "דלא"]) ∧
    (clawing f c i a = true ↔ f = true ∧ c = true ∧ i = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> cases i <;> cases a <;> decide

theorem consequence (s w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 44).take 3 = ["דדריס", "ופסקוה", "לידיה"] ∧
     (words.drop 54).take 4 = ["בהדי", "דשליף", "שדי", "זיהריה"]) ∧
    (venom s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.ClawingConditions
