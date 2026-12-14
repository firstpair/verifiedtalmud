import VerifiedTalmud.Catalog
/-! 5b:5–6. The first flag marks a king, the second a father who held the same office. “The anointed priest in his stead from among his sons” teaches that even a son must be anointed to serve as high priest. “He and his sons… all the days” makes the kingship an inheritance, so a king succeeding his father needs no anointing; a new dynasty does. -/
namespace Talmud.KingSonOfKingNotAnointed
open Catalog

def paragraph5 : List String := ["אמר", "מר", "ואפי'", "כ\"ג", "בן", "כ\"ג", "טעון", "משיחה", "מנלן", "דכתיב", "(ויקרא", "ו,", "טו)", "והכהן", "המשיח", "תחתיו", "מבניו", "נימא", "קרא", "והכהן", "שתחתיו", "מבניו", "מאי", "המשיח", "הא", "קמ\"ל", "דאפי'", "מבניו", "ההוא", "דמשח", "הוי", "כ\"ג", "ואי", "לא", "משח", "לא", "הוי", "כ\"ג"]
def paragraph6 : List String := ["אמר", "מר", "אין", "מושחין", "מלך", "בן", "מלך", "מנלן", "אמר", "רב", "אחא", "בר", "יעקב", "דכתיב", "(דברים", "יז,", "כ)", "למען", "יאריך", "ימים", "על", "ממלכתו", "הוא", "ובניו", "כל", "הימים", "ירושה", "היא"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsAnointing (isKing fatherHeldOffice : Bool) := !isKing || !fatherHeldOffice

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 47).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 13).take 4 = ["והכהן", "המשיח", "תחתיו", "מבניו"]) ∧
    (needsAnointing false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 60).take 6 = ["הוא", "ובניו", "כל", "הימים", "ירושה", "היא"]) ∧
    (needsAnointing true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KingSonOfKingNotAnointed
