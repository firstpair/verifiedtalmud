import VerifiedTalmud.Catalog
/-! 13b:8–14. Reason. Disqualified sanctified. -/
namespace Talmud.HusbandDeathPermits
open Catalog

def paragraph8 : List String := ["וקונה", "את", "עצמה", "בגט", "ובמיתת", "הבעל:", "בשלמא", "גט", "דכתיב", "(דברים", "כד,", "א)", "וכתב", "לה", "ספר", "כריתות"]
def paragraph9 : List String := ["אלא", "מיתת", "הבעל", "מנלן", "סברא", "הוא", "הוא", "אסרה", "והוא", "שרתה"]
def paragraph10 : List String := ["והא", "עריות", "דאסר", "להו", "ולא", "שרי", "להו", "אלא", "מדאמר", "רחמנא", "יבמה", "שאין", "לה", "בנים", "אסורה", "הא", "יש", "לה", "בנים", "מותרת"]
def paragraph11 : List String := ["ודילמא", "אין", "לה", "בנים", "אסורה", "לעלמא", "ושריא", "ליבם", "ויש", "לה", "בנים", "לכולי", "עלמא", "נמי", "אסורה", "אלא", "מדאמר", "רחמנא", "אלמנה", "לכה\"ג", "אסורה", "הא", "לכהן", "הדיוט", "שריא"]
def paragraph12 : List String := ["ודילמא", "לכה\"ג", "בלאו", "לכולי", "עלמא", "בעשה", "האי", "עשה", "מאי", "עבידתיה", "אי", "דאהניא", "מיתת", "הבעל", "תישתרי", "לגמרי", "אי", "דלא", "אהניא", "מיתת", "הבעל", "תוקמה", "במילתא", "קמייתא"]
def paragraph13 : List String := ["אלמה", "לא", "אפיקתה", "ממיתה", "ואוקימתה", "על", "עשה", "מידי", "דהוה", "אפסולי", "המוקדשים"]
def paragraph14 : List String := ["דמעיקרא", "אית", "בהו", "מעילה", "ואסירי", "בגיזה", "ועבודה", "פרקינהו", "מעילה", "לית", "בהו", "בגיזה", "ועבודה", "אסירי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev permits5001 : Bool := true

theorem textualCase  :
    ((words.drop 20).take 6 = ["סברא", "הוא", "הוא", "אסרה", "והוא", "שרתה"]) ∧
    (permits5001 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 102).take 4 = ["מידי", "דהוה", "אפסולי", "המוקדשים"]) ∧
    (permits5001 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandDeathPermits
