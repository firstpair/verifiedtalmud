import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:3–4. The accounts explain retaining Nicanor’s gates by the miracles or by the golden appearance of the copper. The passage ascribes the verse to Solomon. Rabbi Eliezer ben Yaakov describes the copper as shining like gold. -/
namespace Talmud.NicanorEmbracedTheDoor
open Catalog

def paragraph3 : List String := ["בקשו", "להטיל", "את", "חברתה", "עמד", "הוא", "וכרכה", "אמר", "להם", "הטילוני", "עמה", "מיד", "נח", "הים", "מזעפו", "והיה", "מצטער", "על", "חברתה", "כיון", "שהגיע", "לנמלה", "של", "עכו", "היתה", "מבצבצת", "ויוצאה", "מתחת", "דופני", "הספינה", "ויש", "אומרים", "בריה", "שבים", "בלעתה", "והקיאתה", "ליבשה"]
def paragraph4 : List String := ["ועליה", "אמר", "שלמה", "(שיר", "השירים", "א,", "יז)", "קורות", "בתינו", "ארזים", "רהיטנו", "ברותים", "אל", "תיקרי", "ברותים", "אלא", "ברית", "ים", "לפיכך", "כל", "השערים", "שהיו", "במקדש", "נשתנו", "להיות", "של", "זהב", "חוץ", "משערי", "ניקנור", "מפני", "שנעשו", "בו", "נסים", "ויש", "אומרים", "מפני", "שנחושתן", "מוצהבת", "היתה", "ר'", "אליעזר", "בן", "יעקב", "אומר", "נחשת", "קלוניתא", "היתה", "והיתה", "מאירה", "כשל", "זהב"]

def words : List String := paragraph3 ++ paragraph4
abbrev keptCopper (miracle yellowCopper : Bool) : Bool := miracle || yellowCopper
abbrev versePoet : Person := «king-solomon»

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 39).take 1 = ["שלמה"]) else
  if p = «nikanor» then decide ((words.drop 66).take 1 = ["ניקנור"]) else
  if p = «eliezer-ben-yaakov-nicanor» then decide ((words.drop 77).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «nikanor» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 64).take 7 = ["חוץ", "משערי", "ניקנור", "מפני", "שנעשו", "בו", "נסים"]) ∧
    (keptCopper true y = true ∧ keptCopper false false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «eliezer-ben-yaakov-nicanor» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 37).take 3 = ["ועליה", "אמר", "שלמה"]) ∧
    (versePoet = «king-solomon» ∧ keptCopper true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NicanorEmbracedTheDoor
