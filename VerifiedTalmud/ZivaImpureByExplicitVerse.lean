import VerifiedTalmud.Catalog
/-! 55a:14–17. Mar bar Rav Ashi: the place of cut flesh becomes a scar, so it does not truly renew; ziva itself needs a verse. The scapegoat makes others impure yet is itself pure, so a verse is needed (Rav Beivai bar Abaye then discusses carrying); flags: an explicit verse. -/
namespace Talmud.ZivaImpureByExplicitVerse
open Catalog

def paragraph14 : List String := ["והרי", "בשר", "דגזעו", "מחליף", "וטמא", "אמר", "מר", "בר", "רב", "אשי", "בשר", "נעשה", "מקומו", "צלקת"]
def paragraph15 : List String := ["אבל", "הזוב", "זוב", "מנלן", "דתניא", "(ויקרא", "טו,", "ב)", "זובו", "טמא", "לימד", "על", "הזוב", "שהוא", "טמא"]
def paragraph16 : List String := ["והלא", "דין", "הוא", "לאחרים", "גורם", "טומאה", "לעצמו", "לא", "כ\"ש", "שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור", "אף", "אתה", "אל", "תתמה", "על", "זה", "שאע\"פ", "שגורם", "טומאה", "לאחרים", "הוא", "עצמו", "טהור", "ת\"ל", "זובו", "טמא", "לימד", "על", "הזוב", "שהוא", "טמא"]
def paragraph17 : List String := ["ואימא", "ה\"מ", "במגע", "אבל", "במשא", "לא", "מידי", "דהוה", "אשרץ", "אמר", "רב", "ביבי", "בר", "אביי", "במגע", "לא", "איצטריך", "קרא", "דלא", "גרע", "משכבת", "זרע"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev selfImpure (causesOthers verse : Bool) : Bool := causesOthers && verse

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 6).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 78).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 10).take 4 = ["בשר", "נעשה", "מקומו", "צלקת"]) ∧
    (selfImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 38).take 9 = ["שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור"]) ∧
    (selfImpure true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ZivaImpureByExplicitVerse
