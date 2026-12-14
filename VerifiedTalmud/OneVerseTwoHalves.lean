import VerifiedTalmud.Catalog
/-! 56a:5–6. The flag is whether the dreamer paid the interpreter; the preceding lines say Abaye paid and Rava did not. 1 is the beginning of the verse and 2 its end. Abaye is the one who paid. -/
namespace Talmud.OneVerseTwoHalves
open Catalog

def paragraph5 : List String := ["אקרינן", "בחלמין", "(קהלת", "ט,", "ז)", "לך", "אכול", "בשמחה", "לחמך", "לאביי", "אמר", "ליה", "מרווח", "עסקך", "ואכלת", "ושתית", "וקרית", "פסוקא", "מחדוא", "דלבך", "לרבא", "אמר", "ליה", "פסיד", "עסקך", "טבחת", "ולא", "אכלת", "ושתית", "וקרית", "לפכוחי", "פחדך"]
def paragraph6 : List String := ["אקרינן", "(דברים", "כח,", "לח)", "זרע", "רב", "תוציא", "השדה", "לאביי", "א\"ל", "מרישיה", "לרבא", "א\"ל", "מסיפיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev favorable (paid : Bool) := paid
abbrev half (paid : Bool) : Nat := if paid then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 2 = ["מרווח", "עסקך"]) ∧
    (favorable true = true ∧ favorable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["זרע", "רב", "תוציא", "השדה"]) ∧
    (half true = 1 ∧ half false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneVerseTwoHalves
