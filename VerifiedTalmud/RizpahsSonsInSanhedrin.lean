import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:11. Rizpah and her father Aiah identify the line. The aligned English calls the first of her sons Armoni. This Hebrew quotation has a dalet in that position. Record the spelling separately from the identification. Use the actual Sanhedrin quotation before the challenge about Michal. Compare the longer parallel at Yevamot 79a. The aligned English supplies the longer reading. -/
namespace Talmud.RizpahsSonsInSanhedrin
open Catalog

def words : List String := ["כתיב", "(שמואל", "ב", "כא,", "ח)", "ויקח", "המלך", "את", "שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "אדמוני", "ואת", "מפיבושת", "ואת", "חמשת", "בני", "מיכל", "אשר", "ילדה", "לעדריאל", "המחולתי", "וגו'", "וכי", "לעדריאל", "נתנה", "והלא", "לפלטי", "בן", "ליש", "נתנה", "דכתיב", "(שמואל", "א", "כה,", "מד)", "ושאול", "נתן", "את", "מיכל", "בתו", "אשת", "דוד", "לפלטי", "בן", "ליש", "וגו'"]


def firstToken := (words.drop 17).take 1
def brothers := (words.drop 17).take 3
def paternal := (words.drop 26).take 2
def firstFamily := [«rizpah-the-daughter-of-aiyah»,«aiah-father-of-rizpah»,«armoni-son-of-saul»,«mefiboshet-son-of-saul»]

def inPassage (p : Person) : Bool :=
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 10).take 1 = ["רצפה"]) else
  if p = «aiah-father-of-rizpah» then decide ((words.drop 11).take 2 = ["בת", "איה"]) else
  if p = «armoni-son-of-saul» then decide ((words.drop 17).take 1 = ["אדמוני"]) else
  if p = «mefiboshet-son-of-saul» then decide ((words.drop 19).take 1 = ["מפיבושת"]) else
  if p = «mikhal» then decide ((words.drop 21).take 3 = ["חמשת", "בני", "מיכל"]) else
  if p = «adriel» then decide ((words.drop 26).take 2 = ["לעדריאל", "המחולתי"]) else
  false

theorem twoGenerationsAndTheirParent :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     inPassage «aiah-father-of-rizpah» = true ∧
     inPassage «armoni-son-of-saul» = true ∧
     inPassage «mefiboshet-son-of-saul» = true ∧
     (words.drop 8).take 12 = ["שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "אדמוני", "ואת", "מפיבושת"]) ∧
    (firstFamily.Nodup ∧ firstFamily.drop 2 = [«armoni-son-of-saul»,«mefiboshet-son-of-saul»] ∧ brothers = ["אדמוני","ואת","מפיבושת"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whatTheQuotationIncludes :
    (inPassage «mikhal» = true ∧
     inPassage «adriel» = true ∧
     (words.drop 20).take 8 = ["ואת", "חמשת", "בני", "מיכל", "אשר", "ילדה", "לעדריאל", "המחולתי"]) ∧
    (paternal = ["לעדריאל","המחולתי"] ∧ words.count "ברזילי" = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RizpahsSonsInSanhedrin
