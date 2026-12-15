import VerifiedTalmud.Catalog
/-! 12a:5–8. Assume all other answers agree. The two flags indicate inability to answer the same core question, preventing a time-and-place rebuttal. Assume the essential testimony still permits rebuttal. -/
namespace Talmud.SevenInquiriesAndSupplementaryDetails
open Catalog

def paragraph5 : List String := ["תנן", "היו", "בודקין", "אותו", "בשבע", "חקירות", "באיזו", "שבוע", "באיזו", "שנה", "באיזה", "חדש", "בכמה", "בחדש", "באיזה", "יום", "באיזו", "שעה", "באיזה", "מקום", "(ותניא)", "מה", "בין", "חקירות", "לבדיקות", "חקירות", "אמר", "אחד", "מהן", "איני", "יודע", "עדותן", "בטילה", "בדיקות", "אפילו", "שניהם", "אומרים", "אין", "אנו", "יודעים", "עדותן", "קיימת"]
def paragraph6 : List String := ["והוינן", "בה", "מאי", "שנא", "חקירות", "ומאי", "שנא", "בדיקות"]
def paragraph7 : List String := ["ואמרינן", "חקירות", "אמר", "אחד", "מהן", "איני", "יודע", "עדותן", "בטילה", "דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה"]
def paragraph8 : List String := ["בדיקות", "עדות", "שאתה", "יכול", "להזימה", "היא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev survivesOmission (essential unknownA unknownB : Bool) := !(essential && (unknownA || unknownB))

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 5 = ["היו", "בודקין", "אותו", "בשבע", "חקירות"] ∧
     (words.drop 25).take 8 = ["חקירות", "אמר", "אחד", "מהן", "איני", "יודע", "עדותן", "בטילה"] ∧
     (words.drop 59).take 7 = ["דהויא", "לה", "עדות", "שאי", "אתה", "יכול", "להזימה"]) ∧
    (survivesOmission true a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 33).take 9 = ["בדיקות", "אפילו", "שניהם", "אומרים", "אין", "אנו", "יודעים", "עדותן", "קיימת"] ∧
     (words.drop 66).take 6 = ["בדיקות", "עדות", "שאתה", "יכול", "להזימה", "היא"]) ∧
    (survivesOmission false a b ≠ survivesOmission true a b ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SevenInquiriesAndSupplementaryDetails
