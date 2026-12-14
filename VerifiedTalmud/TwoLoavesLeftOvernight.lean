import VerifiedTalmud.Catalog
/-! 46b:21–24. The flags mark a Festival day and that the loaves are consecrated. Consecrated food is not burned on a Festival. The flags mark that lambs may still become available and that the Sages issued a decree. The loaves wait overnight lest lambs come afterwards; Abaye objects that this explains only the time of offering. -/
namespace Talmud.TwoLoavesLeftOvernight
open Catalog

def paragraph21 : List String := ["אמר", "ליה", "אביי", "לעולם", "בבאות", "עם", "הזבח", "ודקא", "קשיא", "לך", "מתודה", "ולחמה", "לחמי", "תודה", "לא", "איקרו", "מנחה", "שתי", "הלחם", "איקרו", "מנחה", "שנא'", "(במדבר", "כח,", "כו)", "בהקריבכם", "מנחה", "חדשה", "לה'"]
def paragraph22 : List String := ["רב", "יוסף", "אמר", "לעולם", "לשריפה", "אתיין", "והיינו", "טעמא", "דלא", "שרפינן", "לפי", "שאין", "שורפין", "קדשים", "ביו\"ט"]
def paragraph23 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "לאו", "מצותן", "בכך", "הכא", "דמצותן", "בכך", "לישרפינהו", "מידי", "דהוה", "אפר", "ושעיר", "של", "יום", "הכיפורים"]
def paragraph24 : List String := ["אלא", "אמר", "רב", "יוסף", "גזירה", "שמא", "יזדמנו", "להם", "כבשים", "לאחר", "מכאן", "א\"ל", "אביי", "תינח", "כל", "זמן", "הקרבתם", "לבתר", "הכי", "לשרפינהו", "מאי", "תעובר", "צורתן", "נמי", "דקתני", "צורת", "הקרבתם"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev burnNow (festival holy : Bool) : Bool := !(festival && holy)
abbrev waitForSheep (sheepMayCome decree : Bool) : Bool := sheepMayCome && decree

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "אביי", "לעולם"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 4 = ["רב", "יוסף", "אמר", "לעולם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 39).take 5 = ["לפי", "שאין", "שורפין", "קדשים", "ביו\"ט"]) ∧
    (burnNow true true = false ∧ burnNow false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 67).take 7 = ["גזירה", "שמא", "יזדמנו", "להם", "כבשים", "לאחר", "מכאן"]) ∧
    (waitForSheep true true = true ∧ waitForSheep false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoLoavesLeftOvernight
