import VerifiedTalmud.Catalog
/-! 84b:7–10. Rabbi Asi reported Rabbi Yoḥanan that measuring and setting down in an alley acquires. Rabbi Zeira suggests he heard it only of measuring into the buyer’s basket. The first flag marks the alley, the second the basket. Rabbi Yaakov reported that it does not acquire. The Gemara resolves: one report speaks of measuring into the basket, the other of measuring onto the ground, which never acquires. -/
namespace Talmud.MeasuredIntoTheBuyersBasketInAnAlley
open Catalog

def paragraph7 : List String := ["גמ׳", "א\"ר", "אסי", "א\"ר", "יוחנן", "מדד", "והניח", "על", "גבי", "סימטא", "קנה"]
def paragraph8 : List String := ["א\"ל", "ר'", "זירא", "לרבי", "אסי", "שמא", "לא", "שמע", "רבי", "אלא", "במודד", "לתוך", "קופתו", "א\"ל", "דמי", "האי", "מרבנן", "כדלא", "גמרי", "אינשי", "שמעתא", "מדד", "לתוך", "קופתו", "מימרא", "בעי"]
def paragraph9 : List String := ["קיבלה", "מיניה", "או", "לא", "קיבלה", "מיניה", "תא", "שמע", "דאמר", "ר'", "ינאי", "אמר", "רבי", "חצר", "השותפין", "קונין", "זה", "מזה", "מאי", "לאו", "על", "גבי", "קרקע", "לא", "לתוך", "קופתו"]
def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "דא\"ר", "יעקב", "א\"ר", "יוחנן", "מדד", "והניח", "על", "גבי", "סימטא", "לא", "קנה", "קשיין", "אהדדי", "אלא", "לאו", "ש\"מ", "כאן", "במודד", "לתוך", "קופתו", "כאן", "במודד", "על", "גבי", "קרקע", "שמע", "מינה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev acquires (inAlley intoBuyersBasket : Bool) := inAlley && intoBuyersBasket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 13).take 1 = ["זירא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 47).take 1 = ["ינאי"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["רבי", "חצר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 8 = ["שמא", "לא", "שמע", "רבי", "אלא", "במודד", "לתוך", "קופתו"]) ∧
    (acquires true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 82).take 9 = ["כאן", "במודד", "לתוך", "קופתו", "כאן", "במודד", "על", "גבי", "קרקע"]) ∧
    (acquires a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MeasuredIntoTheBuyersBasketInAnAlley
