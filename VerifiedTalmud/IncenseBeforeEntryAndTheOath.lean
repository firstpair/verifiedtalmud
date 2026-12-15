import VerifiedTalmud.Catalog
/-! 19b:3–4. Distinguish preparation from subsequent entry. Fix entry with the prepared incense as in the narrative. -/
namespace Talmud.IncenseBeforeEntryAndTheOath
open Catalog

def paragraph3 : List String := ["וכל", "כך", "למה", "שלא", "יתקן", "מבחוץ", "ויכניס", "כדרך", "שהצדוקין", "עושין"]
def paragraph4 : List String := ["ת\"ר", "מעשה", "בצדוקי", "אחד", "שהתקין", "מבחוץ", "והכניס", "ביציאתו", "היה", "שמח", "שמחה", "גדולה", "פגע", "בו", "אביו", "אמר", "לו", "בני", "אף", "על", "פי", "שצדוקין", "אנו", "מתיראין", "אנו", "מן", "הפרושים", "אמר", "לו", "כל", "ימי", "הייתי", "מצטער", "על", "המקרא", "הזה", "(ויקרא", "טז,", "ב)", "כי", "בענן", "אראה", "על", "הכפורת", "אמרתי", "מתי", "יבוא", "לידי", "ואקיימנו", "עכשיו", "שבא", "לידי", "לא", "אקיימנו"]

def words : List String := paragraph3 ++ paragraph4
abbrev targeted (outside brought : Bool) := outside && brought

theorem textualCase (b : Bool) :
    ((words.drop 3).take 7 = ["שלא", "יתקן", "מבחוץ", "ויכניס", "כדרך", "שהצדוקין", "עושין"]) ∧
    (targeted true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    ((words.drop 11).take 6 = ["מעשה", "בצדוקי", "אחד", "שהתקין", "מבחוץ", "והכניס"]) ∧
    (targeted p true = targeted true true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IncenseBeforeEntryAndTheOath
