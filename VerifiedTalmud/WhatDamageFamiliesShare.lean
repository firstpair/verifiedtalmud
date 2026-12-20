import VerifiedTalmud.Catalog
/-! 2a:1–3, 2a:4, 2a:5–7, 2a:10. Use just the mishna’s two contrasts. Pit is stationary, fire moves without life, and Ox and Maveh still require a further distinction. Leave the dispute over Maveh open. Check the stated premises for compensation from the best land. Assume causation and hold the passage’s other liability conditions fixed. Among the thirty-nine Sabbath families compare two acts during one lapse. Rabbi Eliezer counts a derivative beside its own principal. Both approaches count the distinct families separately. The next line contrasts what an impurity can affect. Use one person and one food as witnesses to a strict reduction in the range, unlike the individual Sabbath consequences. -/
namespace Talmud.WhatDamageFamiliesShare
open Catalog

def paragraph1 : List String := ["מתני׳", "ארבעה", "אבות", "נזיקין", "השור", "והבור", "והמבעה", "וההבער"]
def paragraph2 : List String := ["לא", "הרי", "השור", "כהרי", "המבעה", "ולא", "הרי", "המבעה", "כהרי", "השור", "ולא", "זה", "וזה", "שיש", "בהן", "רוח", "חיים", "כהרי", "האש", "שאין", "בו", "רוח", "חיים"]
def paragraph3 : List String := ["ולא", "זה", "וזה", "שדרכן", "לילך", "ולהזיק", "כהרי", "הבור", "שאין", "דרכו", "לילך", "ולהזיק"]
def paragraph4 : List String := ["הצד", "השוה", "שבהן", "שדרכן", "להזיק", "ושמירתן", "עליך", "וכשהזיק", "חב", "המזיק", "לשלם", "תשלומי", "נזק", "במיטב", "הארץ:"]
def paragraph5 : List String := ["גמ׳", "מדקתני", "אבות", "מכלל", "דאיכא", "תולדות", "תולדותיהן", "כיוצא", "בהן", "או", "לאו", "כיוצא", "בהן"]
def paragraph6 : List String := ["גבי", "שבת", "תנן", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "אבות", "מכלל", "דאיכא", "תולדות"]
def paragraph7 : List String := ["תולדותיהן", "כיוצא", "בהן", "לא", "שנא", "אב", "חטאת", "ולא", "שנא", "תולדה", "חטאת", "לא", "שנא", "אב", "סקילה", "ולא", "שנא", "תולדה", "סקילה"]
def paragraph10 : List String := ["גבי", "טומאות", "תנן", "אבות", "הטומאות", "השרץ", "והשכבת", "זרע"]
def context2ap9 : List String := ["ולרבי", "אליעזר", "דמחייב", "אתולדה", "במקום", "אב", "אמאי", "קרי", "ליה", "אב", "ואמאי", "קרי", "לה", "תולדה", "הך", "דהוה", "במשכן", "חשיבא", "קרי", "ליה", "אב", "הך", "דלא", "הוי", "במשכן", "חשיבא", "קרי", "לה", "תולדה"]
def context2ap8 : List String := ["ומאי", "איכא", "בין", "אב", "לתולדה", "נפקא", "מינה", "דאילו", "עביד", "שתי", "אבות", "בהדי", "הדדי", "אי", "נמי", "שתי", "תולדות", "בהדי", "הדדי", "מחייב", "אכל", "חדא", "וחדא", "ואילו", "עביד", "אב", "ותולדה", "דידיה", "לא", "מחייב", "אלא", "חדא"]
def context2bp1 : List String := ["וטמא", "מת", "תולדותיהן", "לאו", "כיוצא", "בהן", "דאילו", "אב", "מטמא", "אדם", "וכלים", "ואילו", "תולדות", "אוכלין", "ומשקין", "מטמא", "אדם", "וכלים", "לא", "מטמא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10

inductive Cause where
  | ox | pit | maveh | fire
  deriving DecidableEq
def alive : Cause → Bool
  | .ox | .maveh => true
  | _ => false
def moves (x : Cause) := decide (x ≠ .pit)
def premises (typical mustGuard harm : Bool) := typical && mustGuard && harm
def countLapse (separate sameFamily : Bool) : Nat := if sameFamily && !separate then 1 else 2
def transmits (primary toPerson : Bool) := primary || !toPerson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context2ap9.drop 0).take 2 = ["ולרבי", "אליעזר"]) else
  false

theorem partition (c : Cause) :
    ((words.drop 1).take 7 = ["ארבעה", "אבות", "נזיקין", "השור", "והבור", "והמבעה", "וההבער"] ∧
     (words.drop 21).take 10 = ["שיש", "בהן", "רוח", "חיים", "כהרי", "האש", "שאין", "בו", "רוח", "חיים"] ∧
     (words.drop 37).take 6 = ["כהרי", "הבור", "שאין", "דרכו", "לילך", "ולהזיק"]) ∧
    ((moves c = true ∧ alive c = false ↔ c = .fire) ∧ (alive c = true ↔ c = .ox ∨ c = .maveh)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem duty (normal duty : Bool) :
    ((words.drop 43).take 7 = ["הצד", "השוה", "שבהן", "שדרכן", "להזיק", "ושמירתן", "עליך"] ∧
     (words.drop 56).take 2 = ["במיטב", "הארץ:"]) ∧
    ((premises normal duty true = true ↔ normal = true ∧ duty = true) ∧ premises normal duty false = false) := by
  refine ⟨by decide, ?_⟩
  cases normal <;> cases duty <;> decide

theorem sabbath (same : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context2ap8.drop 25).take 7 = ["אב", "ותולדה", "דידיה", "לא", "מחייב", "אלא", "חדא"] ∧
     (words.drop 64).take 7 = ["תולדותיהן", "כיוצא", "בהן", "או", "לאו", "כיוצא", "בהן"] ∧
     (words.drop 74).take 5 = ["אבות", "מלאכות", "ארבעים", "חסר", "אחת"] ∧
     (words.drop 86).take 8 = ["לא", "שנא", "אב", "חטאת", "ולא", "שנא", "תולדה", "חטאת"]) ∧
    ((countLapse false same ≠ countLapse true same ↔ same = true)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem countermodel (person : Bool) :
    ((context2bp1.drop 0).take 6 = ["וטמא", "מת", "תולדותיהן", "לאו", "כיוצא", "בהן"] ∧
     (words.drop 105).take 5 = ["אבות", "הטומאות", "השרץ", "והשכבת", "זרע"]) ∧
    ((transmits true person ≠ transmits false person ↔ person = true)) := by
  refine ⟨by decide, ?_⟩
  cases person <;> decide

end Talmud.WhatDamageFamiliesShare
