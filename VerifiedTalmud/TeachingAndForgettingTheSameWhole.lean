import VerifiedTalmud.Catalog
/-! 30b:21–23. Compare the three words describing the object of teaching with the corresponding phrase after birth. Both clauses explicitly describe the whole. The question about adding a second verse is answered by returning to the same four words from Job. Compare the endings without the introductory formulas. -/
namespace Talmud.TeachingAndForgettingTheSameWhole
open Catalog

def paragraph21 : List String := ["ומלמדין", "אותו", "כל", "התורה", "כולה", "שנאמר", "(משלי", "ד", "ד)", "ויורני", "ויאמר", "לי", "יתמך", "דברי", "לבך", "שמור", "מצותי", "וחיה", "ואומר", "(איוב", "כט,", "ד)", "בסוד", "אלוה", "עלי", "אהלי"]
def paragraph22 : List String := ["מאי", "ואומר", "וכי", "תימא", "נביא", "הוא", "דקאמר", "ת\"ש", "בסוד", "אלוה", "עלי", "אהלי"]
def paragraph23 : List String := ["וכיון", "שבא", "לאויר", "העולם", "בא", "מלאך", "וסטרו", "על", "פיו", "ומשכחו", "כל", "התורה", "כולה", "שנאמר", "(בראשית", "ד,", "ז)", "לפתח", "חטאת", "רובץ"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev taught112 := (paragraph21.drop 2).take 3
abbrev forgotten112 := (paragraph23.drop 10).take 3

def inPassage (p : Person) : Bool :=
  if p = «book-of-job» then decide ((words.drop 19).take 1 = ["(איוב"]) else
  false

theorem textualCase  :
    (inPassage «book-of-job» = true ∧
     (words.drop 0).take 5 = ["ומלמדין", "אותו", "כל", "התורה", "כולה"] ∧
     (words.drop 47).take 4 = ["ומשכחו", "כל", "התורה", "כולה"]) ∧
    (taught112 = forgotten112 ∧ taught112.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «book-of-job» = true ∧
     (words.drop 18).take 8 = ["ואומר", "(איוב", "כט,", "ד)", "בסוד", "אלוה", "עלי", "אהלי"] ∧
     (words.drop 26).take 2 = ["מאי", "ואומר"] ∧
     (words.drop 33).take 5 = ["ת\"ש", "בסוד", "אלוה", "עלי", "אהלי"]) ∧
    (paragraph21.reverse.take 4 = paragraph22.reverse.take 4 ∧ paragraph22.length > 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeachingAndForgettingTheSameWhole
