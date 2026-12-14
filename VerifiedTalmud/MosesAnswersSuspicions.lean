import VerifiedTalmud.Catalog
/-! 101a:14–15. The flags record the offering leaving its bounds and being offered by mourners. Both are denied in the exchange. Count leaving the bounds and offering in mourning from the first paragraph and defilement through neglect from the second. -/
namespace Talmud.MosesAnswersSuspicions
open Catalog

def paragraph14 : List String := ["שמא", "חוץ", "למחיצתה", "יצאת", "אמר", "לו", "הן", "בקודש", "היתה", "ודילמא", "באנינות", "אקריבתוה", "ופסלתוה", "אמר", "לו", "משה", "הן", "הקריבוה", "דפסלה", "בהו", "אנינות", "אני", "הקרבתיה"]
def paragraph15 : List String := ["ודילמא", "אגב", "מררייכו", "פשעתו", "בה", "ואיטמאי", "אמר", "לו", "משה", "כך", "אני", "בעיניך", "שאני", "מבזה", "קדשי", "שמים", "ותקראנה", "אותי", "כאלה", "ואפילו", "אלה", "וכאלה", "אין", "אני", "מבזה", "קדשי", "שמים"]

def words : List String := paragraph14 ++ paragraph15
abbrev disqualified (leftBounds mourner : Bool) := leftBounds || mourner

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 15).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 0).take 9 = ["שמא", "חוץ", "למחיצתה", "יצאת", "אמר", "לו", "הן", "בקודש", "היתה"]) ∧
    (disqualified false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 23).take 6 = ["ודילמא", "אגב", "מררייכו", "פשעתו", "בה", "ואיטמאי"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MosesAnswersSuspicions
