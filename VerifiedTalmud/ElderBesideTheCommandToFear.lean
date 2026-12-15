import VerifiedTalmud.Catalog
/-! 32b:15. The argument requires the word for elder immediately before the instruction to fear. The model records the two consecutive words. He begins a counterfactual about how Scripture would be written on that reading. The suggested wording lies beyond this paragraph. -/
namespace Talmud.ElderBesideTheCommandToFear
open Catalog

def words : List String := ["ות\"ק", "משום", "דבעי", "למיסמך", "זקן", "ויראת", "ותנא", "קמא", "מ\"ט", "אי", "ס\"ד", "כדקאמר", "רבי", "יוסי", "הגלילי", "א\"כ", "נכתוב", "רחמנא"]

abbrev juxtaposed := (words.drop 4).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 12).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 3 = ["למיסמך", "זקן", "ויראת"]) ∧
    (juxtaposed = ["זקן","ויראת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 11).take 4 = ["כדקאמר", "רבי", "יוסי", "הגלילי"] ∧
     (words.drop 15).take 3 = ["א\"כ", "נכתוב", "רחמנא"]) ∧
    ((words.reverse.take 2).reverse = ["נכתוב","רחמנא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderBesideTheCommandToFear
