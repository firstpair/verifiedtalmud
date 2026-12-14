import VerifiedTalmud.Catalog
/-! 32b:8–10. Years are taken as twelve months each. A true flag is the boy of nine years and a day, a false one the day-old infant, who is learned from the verse. -/
namespace Talmud.NineYearsAndOneDay
open Catalog

def paragraph8 : List String := ["אלמא", "כי", "מרבי", "קרא", "בן", "יום", "אחד", "מרבי", "ורמינהו", "איש", "אין", "לי", "אלא", "איש", "בן", "תשע", "שנים", "ויום", "אחד", "מנין", "ת\"ל", "(ויקרא", "טו", ")", "ואיש"]
def paragraph9 : List String := ["אמר", "רבא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי", "הי", "הלכתא", "והי", "קרא", "אילימא", "בן", "יום", "אחד", "הלכתא", "ובן", "ט'", "שנים", "ויום", "אחד", "קרא", "קרא", "סתמא", "כתיב"]
def paragraph10 : List String := ["אלא", "בן", "ט'", "שנים", "ויום", "אחד", "הלכתא", "ובן", "יום", "א'", "קרא", "וכי", "מאחר", "דהלכתא", "היא", "קרא", "למה", "לי", "למעוטי", "אשה", "מלובן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev fromTradition (nineYearOld : Bool) := nineYearOld

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 10 = ["איש", "אין", "לי", "אלא", "איש", "בן", "תשע", "שנים", "ויום", "אחד"]) ∧
    (y = 9 → y * 12 = 108) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 54).take 5 = ["ויום", "אחד", "הלכתא", "ובן", "יום"]) ∧
    (fromTradition true = true ∧ fromTradition false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineYearsAndOneDay
