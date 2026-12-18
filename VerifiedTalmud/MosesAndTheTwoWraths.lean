import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 32a:4. The flag says he was confronted by anger. Moses wished to kill the angels of anger and wrath. There were two of wrath; he killed one, so the number of wraths named is two. -/
namespace Talmud.MosesAndTheTwoWraths
open Catalog

def words : List String := ["באותה", "שעה", "ביקש", "משה", "רבינו", "להורגן", "שנאמר", "הרף", "מאף", "ועזוב", "חמה", "(תהלים", "לז,", "ח)", "ויש", "אומרים", "לחימה", "הֲרָגוֹ", "שנאמר", "חמה", "אין", "לי", "(ישעיהו", "כז,", "ד)", "והכתיב", "כי", "יגרתי", "מפני", "האף", "והחמה", "(דברים", "ט,", "יט)", "תרי", "חימה", "הוו", "ואיבעית", "אימא", "גונדא", "דחימה"]

abbrev wraths : Nat := 2
abbrev wouldKill (sage : Person) (angry : Bool) : Bool := decide (sage = «moses») && angry

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 2).take 3 = ["ביקש", "משה", "רבינו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 22).take 3 = ["(ישעיהו", "כז,", "ד)"]) else
  false

theorem textualCase  :
    (participant «isaiah» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 0).take 6 = ["באותה", "שעה", "ביקש", "משה", "רבינו", "להורגן"]) ∧
    (wouldKill «moses» true = true ∧ wouldKill «moses» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «isaiah» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 34).take 3 = ["תרי", "חימה", "הוו"]) ∧
    (wraths = 2 ∧ wraths - 1 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAndTheTwoWraths
