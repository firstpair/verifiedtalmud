import VerifiedTalmud.Catalog
/-! 53b:1. Ravin the Elder supplies the exposition before Rav. The two roles follow the syntax of the report. The single word hu is followed by the two words glossing preservation of status. The quotation and gloss occupy the final three tokens. -/
namespace Talmud.RavinTheElderBeforeRav
open Catalog

def words : List String := ["ולאו", "ממילא", "שמעת", "מינה", "תרגמה", "רבין", "סבא", "קמיה", "דרב", "אמר", "קרא", "הוא", "בהוייתו", "יהא"]

abbrev exchange := («ravin-the-elder»,«rav»)

def inPassage (p : Person) : Bool :=
  if p = «ravin-the-elder» then decide ((words.drop 5).take 2 = ["רבין", "סבא"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «ravin-the-elder» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["תרגמה", "רבין", "סבא", "קמיה", "דרב"]) ∧
    (exchange.1 = «ravin-the-elder» ∧ exchange.2 = «rav» ∧ exchange.1 ≠ exchange.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin-the-elder» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["אמר", "קרא", "הוא", "בהוייתו", "יהא"]) ∧
    (words.reverse.take 3 = ["יהא","בהוייתו","הוא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinTheElderBeforeRav
