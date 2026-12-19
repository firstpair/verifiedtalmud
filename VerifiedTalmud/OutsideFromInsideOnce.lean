import VerifiedTalmud.Catalog
/-! 57b:1–6. Once. Bread. -/
namespace Talmud.OutsideFromInsideOnce
open Catalog

def paragraph1 : List String := ["ואיבעית", "אימא", "חוץ", "מפנים", "בחד", "זימנא", "גמיר"]
def paragraph2 : List String := ["בשלמא", "למ\"ד", "הוי", "היקש", "היינו", "דכתיב", "(ויקרא", "כג,", "יז)", "ממושבותיכם", "תביאו", "לחם", "תנופה"]
def paragraph3 : List String := ["שאין", "ת\"ל", "תביאו", "מה", "ת\"ל", "תביאו", "כל", "שאתה", "מביא", "ממקום", "(למקום)", "אחר", "הרי", "הוא", "כזה", "מה", "להלן", "עשרון", "לחלה", "אף", "כאן", "עשרון", "לחלה"]
def paragraph4 : List String := ["אי", "מה", "להלן", "שני", "עשרונים", "אף", "כאן", "שני", "עשרונים", "ת\"ל", "תהיינה"]
def paragraph5 : List String := ["ולמדנו", "עשרה", "לחמץ", "עשרה", "למצה", "מנין", "ת\"ל", "(ויקרא", "ז,", "יג)", "על", "חלת", "לחם", "חמץ", "נגד", "חמץ", "הבא", "מצה"]
def paragraph6 : List String := ["אלא", "למאן", "דאמר", "(לא)", "הוי", "היקש", "מאי", "איכא", "למימר", "תביאו", "יתירא", "היא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev once5507 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["חוץ", "מפנים", "בחד", "זימנא", "גמיר"]) ∧
    (once5507 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["ממושבותיכם", "תביאו", "לחם", "תנופה"]) ∧
    (once5507 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsideFromInsideOnce
