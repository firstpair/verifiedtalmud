import VerifiedTalmud.Catalog
/-! 148a:1. Compare a deathbed instruction with the same words spoken in health. Assume no separate instrument of assignment. Represent only the suggested route through inheritance. Failure of this route leaves other mechanisms open. -/
namespace Talmud.BequeathingAnOutstandingLoan
open Catalog

def words : List String := ["שכיב", "מרע", "שאמר", "תנו", "הלואתי", "לפלוני", "הלואתו", "לפלוני", "ואף", "על", "גב", "דליתיה", "בבריא", "רב", "פפא", "אמר", "הואיל", "ויורש", "יורשה"]

abbrev passesByWords (deathbed inheritable : Bool) := deathbed && inheritable

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 3 = ["רב", "פפא", "אמר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["שכיב", "מרע", "שאמר", "תנו", "הלואתי", "לפלוני", "הלואתו", "לפלוני"] ∧
     (words.drop 8).take 5 = ["ואף", "על", "גב", "דליתיה", "בבריא"]) ∧
    (passesByWords d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 6 = ["רב", "פפא", "אמר", "הואיל", "ויורש", "יורשה"]) ∧
    (passesByWords true i ≠ passesByWords false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BequeathingAnOutstandingLoan
