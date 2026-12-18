import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:18. Number the two phrases with the word man in the order Rava cites them. Rava reads the doubled word man in the verse as referring to these two. -/
namespace Talmud.MordecaiHamanEpithets
open Catalog

def words : List String := ["אין", "אונס", "אמר", "רבי", "אלעזר", "מלמד", "שכל", "אחד", "ואחד", "השקהו", "מיין", "מדינתו", "לעשות", "כרצון", "איש", "ואיש", "אמר", "רבא", "לעשות", "כרצון", "מרדכי", "והמן,", "מרדכי", "דכתיב", "איש", "יהודי", "המן", "איש", "צר", "ואויב"]

abbrev epithet (p : Person) : Option Nat := if p = «mordekhai» then some 0 else if p = «haman» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  if p = «mordekhai» then decide ((words.drop 20).take 1 = ["מרדכי"]) else
  if p = «haman» then decide ((words.drop 26).take 1 = ["המן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 22).take 4 = ["מרדכי", "דכתיב", "איש", "יהודי"]) ∧
    (epithet «mordekhai» = some 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 26).take 4 = ["המן", "איש", "צר", "ואויב"]) ∧
    (epithet «haman» = some 1 ∧ epithet «mordekhai» ≠ epithet «haman»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MordecaiHamanEpithets
