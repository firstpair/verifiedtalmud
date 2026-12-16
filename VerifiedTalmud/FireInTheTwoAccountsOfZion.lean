import VerifiedTalmud.Catalog
/-! 60b:14. The declaration and the verse from Lamentations use the same two words for fire in Zion, following different verbs. The Zechariah quotation places the word for fire between wall and around. Compare the exact word with the declaration about Zion. -/
namespace Talmud.FireInTheTwoAccountsOfZion
open Catalog

def words : List String := ["אני", "הציתי", "אש", "בציון", "שנאמר", "(איכה", "ד,", "יא)", "ויצת", "אש", "בציון", "ותאכל", "יסודותיה", "ואני", "עתיד", "לבנותה", "באש", "שנאמר", "(זכריה", "ב,", "ט)", "ואני", "אהיה", "לה", "חומת", "אש", "סביב", "ולכבוד", "אהיה", "בתוכה"]

abbrev firstFire109 := (words.drop 2).take 2
abbrev secondFire109 := (words.drop 9).take 2

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 18).take 1 = ["(זכריה"]) else
  false

theorem textualCase  :
    (inPassage «zechariah» = true ∧
     (words.drop 0).take 4 = ["אני", "הציתי", "אש", "בציון"] ∧
     (words.drop 8).take 5 = ["ויצת", "אש", "בציון", "ותאכל", "יסודותיה"]) ∧
    (firstFire109 = secondFire109 ∧ firstFire109.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zechariah» = true ∧
     (words.drop 13).take 4 = ["ואני", "עתיד", "לבנותה", "באש"] ∧
     (words.drop 21).take 6 = ["ואני", "אהיה", "לה", "חומת", "אש", "סביב"]) ∧
    ((words.drop 25).take 1 = firstFire109.take 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FireInTheTwoAccountsOfZion
