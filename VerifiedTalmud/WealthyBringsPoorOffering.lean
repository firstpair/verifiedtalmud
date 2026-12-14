import VerifiedTalmud.Catalog
/-! 41b:5–6. The flags mark a wealthy man, a poor man’s offering, and the second report of Rabbi Hoshaya’s view, transmitted by another student, under which he does fulfil it. Rabbi Elazar, who reports the first version, is taken as the amora ben Pedat. The flags mark a wealthy leper and a poor man’s offering. A poor leper who brings the rich offering fulfils his obligation; a rich leper who brings the poor one does not. The Gemara answers that the leper is different because of the word this. -/
namespace Talmud.WealthyBringsPoorOffering
open Catalog

def paragraph5 : List String := ["גופא", "א\"ר", "אלעזר", "א\"ר", "הושעיא", "מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא", "ורבי", "חגא", "א\"ר", "הושעיא", "יצא"]
def paragraph6 : List String := ["מיתיבי", "מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא", "עשיר", "שהביא", "קרבן", "עני", "לא", "יצא", "שאני", "התם", "דכתיב", "(ויקרא", "יד,", "ב)", "זאת"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfils (wealthy poorOffering lenientView : Bool) : Bool := !(wealthy && poorOffering) || lenientView
abbrev leperFulfils (wealthy poorOffering : Bool) : Bool := !(wealthy && poorOffering)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 5).take 8 = ["מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא"]) ∧
    (fulfils true true false = false ∧ fulfils true true true = true ∧ fulfils false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 19).take 12 = ["מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא", "עשיר", "שהביא", "קרבן", "עני", "לא", "יצא"]) ∧
    (leperFulfils false false = true ∧ leperFulfils true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WealthyBringsPoorOffering
