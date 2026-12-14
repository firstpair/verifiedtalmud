import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:9–10. Rav Sama son of Rava doubts that an acute mourner is barred at a private altar. The flags mark that the blemished priest and the mourner are barred there; the refutation needs both. A priest who sits while serving may eat sacred food and still desecrates; a non-priest, who may not eat, all the more. The first flag marks one who eats sacred food, the second sitting. -/
namespace Talmud.MournerAtAPrivateAltar
open Catalog

def paragraph9 : List String := ["ה\"נ", "לפרוך", "מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "בבמה", "מתקיף", "לה", "רב", "סמא", "בריה", "דרבא", "ומאן", "לימא", "לן", "דאונן", "אסור", "בבמה", "דלמא", "שרי", "בבמה"]
def paragraph10 : List String := ["רב", "משרשיא", "אמר", "אתיא", "ק\"ו", "מיושב", "מה", "יושב", "שאוכל", "אם", "עבד", "חילל", "זר", "שאינו", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]

def words : List String := paragraph9 ++ paragraph10
abbrev refutes (blemishedBarredAtBamah mournerBarredAtBamah : Bool) := blemishedBarredAtBamah && mournerBarredAtBamah
abbrev desecrates (eatsSacred sitting : Bool) := sitting || !eatsSacred

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rava» then decide ((words.drop 12).take 4 = ["רב", "סמא", "בריה", "דרבא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 25).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 16).take 6 = ["ומאן", "לימא", "לן", "דאונן", "אסור", "בבמה"]) ∧
    (refutes b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 31).take 6 = ["מה", "יושב", "שאוכל", "אם", "עבד", "חילל"]) ∧
    (desecrates true true = true ∧ desecrates false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MournerAtAPrivateAltar
