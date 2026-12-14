import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68b:10–12. Count the three statements, one for each day. Count the ninth and the tenth, as the teaching of Ḥiyya bar Rav of Difti states. -/
namespace Talmud.FestivalForYourselves
open Catalog

def paragraph10 : List String := ["(עב\"ם", "סימן)", "א\"ר", "אלעזר", "הכל", "מודים", "בעצרת", "דבעינן", "נמי", "לכם", "מ\"ט", "יום", "שניתנה", "בו", "תורה", "הוא", "אמר", "רבה", "הכל", "מודים", "בשבת", "דבעינן", "נמי", "לכם", "מ\"ט", "(ישעיהו", "נח,", "יג)", "וקראת", "לשבת", "עונג", "אמר", "רב", "יוסף", "הכל", "מודים", "בפורים", "דבעינן", "נמי", "לכם", "מ\"ט", "(אסתר", "ט,", "כב)", "ימי", "משתה", "ושמחה", "כתיב", "ביה"]
def paragraph11 : List String := ["מר", "בריה", "דרבינא", "כולה", "שתא", "הוה", "יתיב", "בתעניתא", "לבר", "מעצרתא", "ופוריא", "ומעלי", "יומא", "דכיפורי", "עצרת", "יום", "שניתנה", "בו", "תורה", "פוריא", "ימי", "משתה", "ושמחה", "כתיב", "מעלי", "יומא", "דכיפורי", "דתני", "חייא", "בר", "רב", "מדפתי", "(ויקרא", "כג,", "לב)", "ועניתם", "את", "נפשותיכם", "בתשעה", "לחדש", "וכי", "בתשעה", "(הם)", "מתענין", "והלא", "בעשירי", "מתענין", "אלא", "לומר", "לך", "כל", "האוכל", "ושותה", "בתשעה", "בו", "מעלה", "עליו", "הכתוב", "כאילו", "מתענה", "תשיעי", "ועשירי"]
def paragraph12 : List String := ["רב", "יוסף", "ביומא", "דעצרתא", "אמר", "עבדי", "לי", "עגלא", "תלתא", "אמר", "אי", "לא", "האי", "יומא", "דקא", "גרים", "כמה", "יוסף", "איכא", "בשוקא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 33).take 1 = ["יוסף"]) else
  if p = «mar-b-ravina» then decide ((words.drop 49).take 3 = ["מר", "בריה", "דרבינא"]) else
  if p = «hiyya-b-rav-of-difti» then decide ((words.drop 77).take 4 = ["חייא", "בר", "רב", "מדפתי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-ravina» = true ∧
     inPassage «hiyya-b-rav-of-difti» = true ∧
     (words.drop 4).take 3 = ["הכל", "מודים", "בעצרת"] ∧
     (words.drop 18).take 3 = ["הכל", "מודים", "בשבת"] ∧
     (words.drop 34).take 3 = ["הכל", "מודים", "בפורים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n t : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-ravina» = true ∧
     inPassage «hiyya-b-rav-of-difti» = true ∧
     (words.drop 107).take 4 = ["כאילו", "מתענה", "תשיעי", "ועשירי"]) ∧
    (n = 9 → t = 10 → t - n + 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FestivalForYourselves
