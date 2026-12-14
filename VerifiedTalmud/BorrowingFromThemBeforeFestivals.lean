import VerifiedTalmud.Catalog
/-! 6b:7. Lending gives them profit; borrowing diminishes them. Abaye: borrowing is forbidden only as a decree on account of lending. Rava: the entire prohibition is because the gentile goes and gives thanks to his idol; whether one lends or borrows does not matter. The first flag marks that he gives thanks, the second lending. -/
namespace Talmud.BorrowingFromThemBeforeFestivals
open Catalog

def words : List String := ["להשאילן", "ולשאול", "מהן", "כו':", "בשלמא", "להשאילן", "דקא", "מרווח", "להו", "אבל", "לשאול", "מהן", "מעוטי", "קא", "ממעט", "להו", "אמר", "אביי", "גזרה", "לשאול", "מהן", "אטו", "להשאילן", "רבא", "אמר", "כולה", "משום", "דאזיל", "ומודה", "הוא:"]

abbrev profits (lend : Bool) : Bool := lend
abbrev abayeForbids (lend borrow : Bool) : Bool := profits lend || borrow
abbrev ravaForbids (givesThanks lend : Bool) : Bool := givesThanks

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 23).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["גזרה", "לשאול", "מהן", "אטו", "להשאילן"]) ∧
    (abayeForbids false true = true ∧ profits false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["כולה", "משום", "דאזיל", "ומודה"]) ∧
    (ravaForbids true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BorrowingFromThemBeforeFestivals
