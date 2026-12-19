import VerifiedTalmud.Catalog
/-! 7b:3–8. Al. Al biur. -/
namespace Talmud.BlessingOnRemovingChametz
open Catalog

def paragraph3 : List String := ["התם", "היכי", "נימא", "נימא", "למול", "לא", "סגיא", "דלאו", "איהו", "מהיל", "אבי", "הבן", "מאי", "איכא", "למימר", "אין", "הכי", "נמי"]
def paragraph4 : List String := ["מיתיבי", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "השחיטה", "התם", "נמי", "היכי", "נימא", "נימא", "לשחוט", "לא", "סגיא", "דלאו", "איהו", "שחט"]
def paragraph5 : List String := ["פסח", "וקדשים", "מאי", "איכא", "למימר", "אין", "הכי", "נמי"]
def paragraph6 : List String := ["מיתיבי", "העושה", "לולב", "לעצמו", "מברך", "שהחיינו", "וקימנו", "והגיענו", "לזמן", "הזה", "נטלו", "לצאת", "בו", "אומר", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "נטילת", "לולב", "שאני", "התם", "דבעידנא", "דאגבהה", "נפק", "ביה"]
def paragraph7 : List String := ["אי", "הכי", "לצאת", "בו", "יצא", "בו", "מיבעי", "ליה", "אין", "הכי", "נמי", "ומשום", "דקא", "בעי", "למיתנא", "סיפא", "לישב", "בסוכה", "תנא", "רישא", "נמי", "לצאת", "בו"]
def paragraph8 : List String := ["דקתני", "סיפא", "העושה", "סוכה", "לעצמו", "אומר", "ברוך", "אתה", "ה'", "שהחיינו", "וקימנו", "והגיענו", "לזמן", "הזה", "נכנס", "לישב", "בה", "אומר", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "לישב", "בסוכה", "והלכתא", "על", "ביעור", "חמץ"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev al5002 : Bool := true

theorem textualCase  :
    ((words.drop 24).take 2 = ["על", "השחיטה"]) ∧
    (al5002 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 120).take 4 = ["והלכתא", "על", "ביעור", "חמץ"]) ∧
    (al5002 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingOnRemovingChametz
