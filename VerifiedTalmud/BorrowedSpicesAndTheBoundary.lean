import VerifiedTalmud.Catalog
/-! 37a:19–20. The flag marks a vessel designated for one brother; the numbers stand for his boundary and the household’s. Designated vessels follow that brother; others follow where the household goes. The first flag marks Rabbi Yehuda’s view, the second an ingredient with substance. He exempts water, which has no substance; salt still restricts. -/
namespace Talmud.BorrowedSpicesAndTheBoundary
open Catalog

def paragraph19 : List String := ["כלים", "המיוחדין", "לאחד", "מן", "האחין", "שבבית", "הרי", "אלו", "כרגליו", "ושאין", "מיוחדין", "הרי", "אלו", "כמקום", "שהולכין"]
def paragraph20 : List String := ["השואל", "כלי", "מחבירו", "מעיו\"ט", "כרגלי", "השואל", "ביו\"ט", "כרגלי", "המשאיל", "וכן", "האשה", "ששאלה", "מחברתה", "תבלין", "ומים", "ומלח", "לעיסתה", "הרי", "אלו", "כרגלי", "שתיהן", "ר'", "יהודה", "פוטר", "במים", "מפני", "שאין", "בהן", "ממש:"]

def words : List String := paragraph19 ++ paragraph20
abbrev limitOf (designated : Bool) (brother household : Nat) : Nat := if designated then brother else household
abbrev restricts (yehudaView substance : Bool) : Bool := !yehudaView || substance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["כלים", "המיוחדין", "לאחד", "מן", "האחין", "שבבית", "הרי", "אלו", "כרגליו"]) ∧
    (limitOf true 1 2 = 1 ∧ limitOf false 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 7 = ["ר'", "יהודה", "פוטר", "במים", "מפני", "שאין", "בהן"]) ∧
    (restricts true false = false ∧ restricts y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BorrowedSpicesAndTheBoundary
