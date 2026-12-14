import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 99b:9. Rav’s inference from Reuben going out in the wheat harvest is modeled by a flag for what is free to take. Number the plant names offered by Rav and Levi in order. A third identification follows in the name of Rabbi Yonatan, who is not modeled here. -/
namespace Talmud.MandrakeIdentifications
open Catalog

def words : List String := ["וילך", "ראובן", "בימי", "קציר", "חטים", "אמר", "רבא", "בר'", "יצחק", "אמר", "רב", "מכאן", "לצדיקים", "שאין", "פושטין", "ידיהן", "בגזל", "וימצא", "דודאים", "בשדה", "מאי", "דודאים", "אמר", "רב", "יברוחי", "לוי", "אמר", "סיגלי", "ר'", "יונתן", "אמר", "(סיבסוך)", "[סביסקי]:"]

abbrev gloss (p : Person) : Option Nat := if p = «rav» then some 0 else if p = «levi-b-sisi» then some 1 else none
abbrev robbery (ownerless : Bool) := !ownerless

def inPassage (p : Person) : Bool :=
  if p = «rava-b-yitzhak» then decide ((words.drop 6).take 3 = ["רבא", "בר'", "יצחק"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "מכאן"]) else
  if p = «reuben» then decide ((words.drop 1).take 1 = ["ראובן"]) else
  if p = «levi-b-sisi» then decide ((words.drop 25).take 2 = ["לוי", "אמר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «reuben» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 11).take 6 = ["מכאן", "לצדיקים", "שאין", "פושטין", "ידיהן", "בגזל"]) ∧
    (robbery o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rava-b-yitzhak» = true ∧
     inPassage «rav» = true ∧
     inPassage «reuben» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 20).take 8 = ["מאי", "דודאים", "אמר", "רב", "יברוחי", "לוי", "אמר", "סיגלי"]) ∧
    (gloss «rav» = some 0 ∧ gloss «levi-b-sisi» = some 1 ∧ gloss «rav» ≠ gloss «levi-b-sisi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MandrakeIdentifications
