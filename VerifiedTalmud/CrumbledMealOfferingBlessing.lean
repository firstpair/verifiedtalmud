import VerifiedTalmud.Catalog
/-! 75b:5–7. The first flag marks pieces of an olive-bulk, the second pieces crushed back into flour. Olive-bulk pieces require the blessing over bread; smaller ones do not. On that view the meal offering is crushed back into flour, so by Rav Yosef’s rule one could not say the blessing over bread on it. -/
namespace Talmud.CrumbledMealOfferingBlessing
open Catalog

def paragraph5 : List String := ["רבי", "שמעון", "אומר", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "אין", "בהן", "פתיתה", "אמר", "רב", "יוסף", "האי", "חביצא", "דאית", "בה", "פירורין", "כזית", "מברכינן", "עליה", "המוציא", "לחם", "מן", "הארץ", "אי", "לית", "בה", "פירורין", "כזית", "מברכינן", "עליה", "בורא", "מיני", "מזונות"]
def paragraph6 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "היה", "עומד", "ומקריב", "מנחות", "בירושלים", "אומר", "ברוך", "שהחיינו", "וקימנו", "נטלן", "לאכלן", "אומר", "המוציא", "לחם", "מן", "הארץ", "ותנן", "וכולן", "פתיתים", "בכזית"]
def paragraph7 : List String := ["אמר", "ליה", "אביי", "ולתנא", "דבי", "רבי", "ישמעאל", "דאמר", "מפרכן", "עד", "שמחזירן", "לסלתן", "הכי", "נמי", "דלא", "מברך", "המוציא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev hamotzi (oliveSized crushedToFlour : Bool) := oliveSized && !crushedToFlour

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 4 = ["אמר", "רב", "יוסף", "האי"]) else
  if p = «abaye» then decide ((words.drop 63).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 67).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 7 = ["דאית", "בה", "פירורין", "כזית", "מברכינן", "עליה", "המוציא"]) ∧
    (hamotzi true false = true ∧ hamotzi false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 71).take 4 = ["מפרכן", "עד", "שמחזירן", "לסלתן"]) ∧
    (hamotzi o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CrumbledMealOfferingBlessing
