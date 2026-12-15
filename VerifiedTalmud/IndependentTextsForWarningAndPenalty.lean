import VerifiedTalmud.Catalog
/-! 5b:11–14. Compare exactly one shared parent with two. Exclude an inference from relative severity as an independent source. Treat the prohibition and penalty as separate textual requirements. -/
namespace Talmud.IndependentTextsForWarningAndPenalty
open Catalog

def paragraph11 : List String := ["אמר", "לו", "לימדתנו", "רבינו", "שאין", "עונשין", "מן", "הדין", "דתניא", "(ויקרא", "כ,", "יז)", "איש", "אשר", "יקח", "[את]", "אחותו", "בת", "אביו", "או", "בת", "אמו", "אין", "לי", "אלא", "בת", "אביו", "שלא", "בת", "אמו", "ובת", "אמו", "שלא", "בת", "אביו", "בת", "אמו", "ובת", "אביו", "מנין", "ת\"ל", "ערות", "אחותו", "גילה"]
def paragraph12 : List String := ["עד", "שלא", "יאמר", "יש", "לי", "בדין", "אם", "ענש", "על", "בת", "אביו", "שלא", "בת", "אמו", "ובת", "אמו", "שלא", "בת", "אביו", "בת", "אביו", "ובת", "אמו", "לא", "כל", "שכן", "הא", "למדת", "שאין", "עונשין", "מן", "הדין"]
def paragraph13 : List String := ["עונש", "שמענו", "אזהרה", "מנין", "תלמוד", "לומר", "(ויקרא", "יח,", "ט)", "ערות", "אחותך", "בת", "אביך", "או", "בת", "אמך", "אין", "לי", "אלא", "בת", "אביו", "שלא", "בת", "אמו", "ובת", "אמו", "שלא", "בת", "אביו", "בת", "אביו", "ובת", "אמו", "מנין", "תלמוד", "לומר", "(ויקרא", "יח,", "יא)", "ערות", "בת", "אשת", "אביך", "מולדת", "אביך", "אחותך", "היא"]
def paragraph14 : List String := ["עד", "שלא", "יאמר", "יש", "לי", "מן", "הדין", "מה", "אם", "הוזהר", "על", "בת", "אמו", "שלא", "בת", "אביו", "ובת", "אביו", "שלא", "בת", "אמו", "בת", "אביו", "ובת", "אמו", "לא", "כל", "שכן", "הא", "למדת", "שאין", "מזהירין", "מן", "הדין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev established (singleParent extraText : Bool) := singleParent || extraText
abbrev bothGrounds (singleParent penalty warning : Bool) := established singleParent penalty && established singleParent warning

theorem textualCase (s : Bool) :
    ((words.drop 35).take 9 = ["בת", "אמו", "ובת", "אביו", "מנין", "ת\"ל", "ערות", "אחותו", "גילה"] ∧
     (words.drop 70).take 6 = ["הא", "למדת", "שאין", "עונשין", "מן", "הדין"]) ∧
    (established s true ≠ established s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 76).take 4 = ["עונש", "שמענו", "אזהרה", "מנין"] ∧
     (words.drop 151).take 6 = ["הא", "למדת", "שאין", "מזהירין", "מן", "הדין"]) ∧
    (bothGrounds false true w = w ∧ bothGrounds false false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IndependentTextsForWarningAndPenalty
