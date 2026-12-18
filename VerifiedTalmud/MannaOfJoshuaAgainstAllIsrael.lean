import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 76a:1. The flag says the person is Joshua, the number is the share of all the rest of Israel. Joshua alone received as much as everyone else together. Words are numbered: 0 is “man” (איש), 1 is “the man” (והאיש). Joshua’s verse says 0, Moses’s says 1, and only identical forms are compared. -/
namespace Talmud.MannaOfJoshuaAgainstAllIsrael
open Catalog

def words : List String := ["זה", "יהושע", "שירד", "לו", "מן", "כנגד", "כל", "ישראל", "כתיב", "הכא", "איש", "וכתיב", "התם", "(במדבר", "כז,", "יח)", "קח", "לך", "את", "יהושע", "בן", "נון", "איש", "אשר", "רוח", "בו", "ואימא", "משה", "דכתיב", "(במדבר", "יב,", "ג)", "והאיש", "משה", "ענו", "מאד", "דנין", "איש", "מאיש", "ואין", "דנין", "איש", "מוהאיש"]

abbrev share (isJoshua : Bool) (everyone : Nat) : Nat := if isJoshua then everyone else 1
abbrev analogous (word1 word2 : Nat) : Bool := word1 = word2

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 0).take 2 = ["זה", "יהושע"]) else
  if p = «moses» then decide ((words.drop 32).take 2 = ["והאיש", "משה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «nun1» then decide ((words.drop 20).take 2 = ["בן", "נון"]) else
  false

theorem textualCase (n : Nat) :
    (participant «nun1» = true) ∧
    ((inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 8 = ["זה", "יהושע", "שירד", "לו", "מן", "כנגד", "כל", "ישראל"]) ∧
    (share true n = n ∧ share false n = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [share]

theorem consequence  :
    (participant «nun1» = true) ∧
    ((inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     (words.drop 36).take 7 = ["דנין", "איש", "מאיש", "ואין", "דנין", "איש", "מוהאיש"]) ∧
    (analogous 0 0 = true ∧ analogous 0 1 = false ∧ share true 600 = 600)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MannaOfJoshuaAgainstAllIsrael
