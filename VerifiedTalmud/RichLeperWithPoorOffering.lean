import VerifiedTalmud.Catalog
/-! 28a:22–24. The first flag marks a wealthy leper, the second that he brought the poor man’s offering: a poor man who brings the rich offering has fulfilled his duty, a rich man who brings the poor one has not. The leper is excluded by the word “this”; outside the leper, the poor offering suffices. Rabbi Ḥagga is taken to be the catalog’s Rabbi Ḥaggai. -/
namespace Talmud.RichLeperWithPoorOffering
open Catalog

def paragraph22 : List String := ["ולר'", "חגא", "א\"ר", "אושעיא", "דאמר", "יצא", "מאי", "איכא", "למימר", "תני", "ואח\"כ", "לקח", "ואמר"]
def paragraph23 : List String := ["מיתיבי", "מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא", "עשיר", "שהביא", "קרבן", "עני", "לא", "יצא", "תיובתא", "דר'", "חגא", "א\"ר", "אושעיא"]
def paragraph24 : List String := ["אמר", "לך", "שאני", "גבי", "מצורע", "דמיעט", "רחמנא", "(ויקרא", "יד,", "ב)", "זאת"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev fulfilled (wealthy broughtPoor : Bool) : Bool := !(wealthy && broughtPoor)
abbrev haggaFulfilled (leper wealthyWithPoor : Bool) : Bool := !(leper && wealthyWithPoor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 1).take 1 = ["חגא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 14).take 6 = ["מצורע", "עני", "שהביא", "קרבן", "עשיר", "יצא"]) ∧
    (fulfilled false false = true ∧ fulfilled true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 33).take 5 = ["שאני", "גבי", "מצורע", "דמיעט", "רחמנא"]) ∧
    (haggaFulfilled true true = false ∧ haggaFulfilled false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RichLeperWithPoorOffering
