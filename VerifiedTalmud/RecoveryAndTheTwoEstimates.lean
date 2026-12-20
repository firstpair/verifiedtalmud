import VerifiedTalmud.Catalog
/-! 78b:1, 78b:14, 78b:15. Rabbi Neḥemya applies the verse to an initially fatal assessment followed by improvement and eventual death. Compare a rule using just the endpoints with the exception for an intervening improvement. Represent the listed changes of target category together by a failed class test, with the other two conditions left open. Hold category and fatal outcome fixed. The two crossed cases exclude substituting sufficient force at either site for sufficient force at both sites. -/
namespace Talmud.RecoveryAndTheTwoEstimates
open Catalog

def paragraph1 : List String := ["על", "משענתו", "ונקה", "המכה", "וכי", "תעלה", "על", "דעתך", "שזה", "מהלך", "בשוק", "וזה", "נהרג", "אלא", "זה", "שאמדוהו", "למיתה", "והקל", "ממה", "שהיה", "ולאחר", "כך", "הכביד", "ומת", "שהוא", "פטור"]
def paragraph14 : List String := ["מתני׳", "נתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם", "לעובד", "כוכבים", "והרג", "את", "ישראל", "לנפלים", "והרג", "את", "בן", "קיימא", "פטור"]
def paragraph15 : List String := ["נתכוין", "להכותו", "על", "מתניו", "ולא", "היה", "בה", "כדי", "להמיתו", "על", "מתניו", "והלכה", "לה", "על", "לבו", "והיה", "בה", "כדי", "להמיתו", "על", "לבו", "ומת", "פטור", "נתכוין", "להכותו", "על", "לבו"]
def context78ap19 : List String := ["גמ׳", "תנו", "רבנן", "את", "זו", "דרש", "רבי", "נחמיה", "(שמות", "כא,", "יט)", "אם", "יקום", "והתהלך", "בחוץ"]
def context79ap1 : List String := ["והיה", "בה", "כדי", "להמית", "על", "לבו", "והלכה", "לה", "על", "מתניו", "ולא", "היה", "בה", "כדי", "להמית", "על", "מתניו", "ומת", "פטור"]
def words : List String := paragraph1 ++ paragraph14 ++ paragraph15

def liable (sameClass intendedEnough actualEnough : Bool) :=
  sameClass && intendedEnough && actualEnough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context78ap19.drop 5).take 3 = ["דרש", "רבי", "נחמיה"]) else
  false

theorem courseOfIllness (i improved d : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 4 = ["על", "משענתו", "ונקה", "המכה"] ∧
     (words.drop 15).take 9 = ["שאמדוהו", "למיתה", "והקל", "ממה", "שהיה", "ולאחר", "כך", "הכביד", "ומת"]) ∧
    ((i && d) ≠ (i && !improved && d) ↔ i = true ∧ improved = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases improved <;> cases d <;> decide

theorem firstMismatch (i a : Bool) :
    ((words.drop 27).take 7 = ["נתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם"] ∧
     (words.drop 39).take 6 = ["לנפלים", "והרג", "את", "בן", "קיימא", "פטור"]) ∧
    (liable false i a = false ∧ liable true i a = (i && a)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem bothEstimates (i a : Bool) :
    ((context79ap1.drop 6).take 13 = ["והלכה", "לה", "על", "מתניו", "ולא", "היה", "בה", "כדי", "להמית", "על", "מתניו", "ומת", "פטור"] ∧
     (words.drop 49).take 7 = ["ולא", "היה", "בה", "כדי", "להמיתו", "על", "מתניו"] ∧
     (words.drop 68).take 4 = ["נתכוין", "להכותו", "על", "לבו"]) ∧
    (liable true i a ≠ (i || a) ↔ i ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.RecoveryAndTheTwoEstimates
