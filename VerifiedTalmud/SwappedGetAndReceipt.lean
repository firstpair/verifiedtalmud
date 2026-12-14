import VerifiedTalmud.Catalog
/-! 91b:6–7. Count the husband and the levir as one each. The flags record that the bill of divorce went to the man and the receipt to the woman. -/
namespace Talmud.SwappedGetAndReceipt
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "תא", "שמע", "כל", "עריות", "שאמרו", "פוטרות", "צרותיהן", "הלכו", "צרות", "ונישאו", "ונמצאו", "אלו", "אילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה", "ואמאי", "נימא", "מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאמתוני"]
def paragraph7 : List String := ["אמר", "רבא", "תא", "שמע", "כתב", "סופר", "גט", "לאיש", "ושובר", "לאשה", "וטעה", "ונתן", "גט", "לאשה", "ושובר", "לאיש", "ונתנו", "זה", "לזה", "וזה", "לזה"]

def words : List String := paragraph6 ++ paragraph7
abbrev proper (getToMan receiptToWoman : Bool) := getToMan && receiptToWoman

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["תצא", "מזה", "ומזה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 6 = ["וטעה", "ונתן", "גט", "לאשה", "ושובר", "לאיש"]) ∧
    (proper g r = true ↔ g = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.SwappedGetAndReceipt
