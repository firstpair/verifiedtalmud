import VerifiedTalmud.Catalog
/-! 100a:4–8. Compare a relative’s death strictly before or after midday. Under the proposed reconciliation the earlier case precedes eligibility for Passover. Hold the absence of another person to arrange burial fixed in the exceptional case. The comparison tests the proposed argument. -/
namespace Talmud.AbayesMiddayDistinction
open Catalog

def paragraph4 : List String := ["אביי", "אמר", "לא", "קשיא", "כאן", "שמת", "קודם", "חצות", "כאן", "שמת", "לאחר", "חצות", "קודם", "חצות", "דלא", "איחזי", "לפסח", "חיילא", "עליה", "אנינות", "אחר", "חצות", "דאיחזי", "לפסח", "לא", "חיילא", "עליה", "אנינות"]
def paragraph5 : List String := ["ומנא", "תימרא", "דשני", "ליה", "בין", "קודם", "חצות", "בין", "לאחר", "חצות", "דתניא", "(ויקרא", "כא,", "ג)", "לה", "יטמא", "מצוה", "לא", "רצה", "מטמאין", "אותו", "על", "כרחו", "ומעשה", "ביוסף", "הכהן", "שמתה", "אשתו", "בערב", "הפסח", "ולא", "רצה", "ליטמא", "ונמנו", "אחיו", "הכהנים", "וטימאוהו", "בעל", "כרחו"]
def paragraph6 : List String := ["ורמינהי", "(במדבר", "ו,", "ז)", "ולאחותו", "מה", "ת\"ל", "הרי", "שהלך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "ושמע", "שמת", "לו", "מת", "יכול", "יטמא", "אמרת", "(במדבר", "ו,", "ז)", "לא", "יטמא"]
def paragraph7 : List String := ["יכול", "כשם", "שלא", "יטמא", "לאחותו", "כך", "אין", "מטמא", "למת", "מצוה", "ת\"ל", "ולאחותו", "לאחותו", "הוא", "דאינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה"]
def paragraph8 : List String := ["לאו", "ש\"מ", "כאן", "קודם", "חצות", "כאן", "לאחר", "חצות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev attend (beforeNoon unattended : Bool) := beforeNoon || unattended

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «joseph-the-priest» then decide ((words.drop 52).take 2 = ["ביוסף", "הכהן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «joseph-the-priest» = true ∧
     (words.drop 0).take 12 = ["אביי", "אמר", "לא", "קשיא", "כאן", "שמת", "קודם", "חצות", "כאן", "שמת", "לאחר", "חצות"] ∧
     (words.drop 51).take 7 = ["ומעשה", "ביוסף", "הכהן", "שמתה", "אשתו", "בערב", "הפסח"] ∧
     (words.drop 92).take 2 = ["לא", "יטמא"]) ∧
    (attend b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «joseph-the-priest» = true ∧
     (words.drop 106).take 9 = ["לאחותו", "הוא", "דאינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה"] ∧
     (words.drop 115).take 8 = ["לאו", "ש\"מ", "כאן", "קודם", "חצות", "כאן", "לאחר", "חצות"]) ∧
    (attend b true ≠ attend b false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AbayesMiddayDistinction
