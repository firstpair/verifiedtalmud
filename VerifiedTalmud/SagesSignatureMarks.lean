import VerifiedTalmud.Catalog
/-! 36a:9. Number the five marks in the order listed: fish, palm branch, the letter samekh, the letter ayin and a mast. Each sage has his own mark, which is why the marks could identify them. -/
namespace Talmud.SagesSignatureMarks
open Catalog

def words : List String := ["ובסימנא", "לא", "והא", "רב", "צייר", "כורא", "ורבי", "חנינא", "צייר", "חרותא", "רב", "חסדא", "סמך", "ורב", "הושעיא", "עין", "רבה", "בר", "רב", "הונא", "צייר", "מכותא", "שאני", "רבנן", "דבקיאין", "סימנייהו"]

abbrev mark (p : Person) : Option Nat := if p = «rav» then some 0 else if p = «rabbi-chanina-b-chama» then some 1 else if p = «rav-chisda» then some 2 else if p = «rav-hoshaya» then some 3 else if p = «rabbah-b-rav-huna» then some 4 else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["רב", "צייר", "כורא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 7).take 1 = ["חנינא"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 1 = ["חסדא"]) else
  if p = «rav-hoshaya» then decide ((words.drop 14).take 1 = ["הושעיא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 16).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 7 = ["רב", "צייר", "כורא", "ורבי", "חנינא", "צייר", "חרותא"]) ∧
    (mark «rav» = some 0 ∧ mark «rabbi-chanina-b-chama» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 10).take 12 = ["רב", "חסדא", "סמך", "ורב", "הושעיא", "עין", "רבה", "בר", "רב", "הונא", "צייר", "מכותא"]) ∧
    (mark «rav-chisda» ≠ mark «rav-hoshaya» ∧ mark «rav-hoshaya» ≠ mark «rabbah-b-rav-huna» ∧ mark «rabbah-b-rav-huna» = some 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SagesSignatureMarks
