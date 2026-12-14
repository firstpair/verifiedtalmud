import VerifiedTalmud.Catalog
/-! 30a:9–11. The model numbers the targets: 0 for the Land of Israel, 1 for Jerusalem, 2 for the Temple. One abroad focuses on the Land, one in the Land on Jerusalem, one in Jerusalem on the Temple. The first flag marks setting out early, the second that the time for Shema had come; they prayed before it came and recited Shema later on the road. Levi, Shmuel’s father’s companion, is Levi ben Sisi; Rabbi Avin or Rabbi Avina of the previous paragraph is left unnamed. -/
namespace Talmud.FacingJerusalemAndPrayingEarly
open Catalog

def paragraph9 : List String := ["היה", "עומד", "בח\"ל", "יכוין", "את", "לבו", "כנגד", "ארץ", "ישראל", "שנא'", "(מלכים", "א", "ח,", "מח)", "והתפללו", "אליך", "דרך", "ארצם", "היה", "עומד", "בארץ", "ישראל", "יכוין", "את", "לבו", "כנגד", "ירושלים", "שנאמר", "(מלכים", "א", "ח,", "מד)", "והתפללו", "אל", "ה'", "דרך", "העיר", "אשר", "בחרת", "היה", "עומד", "בירושלים", "יכוין", "את", "לבו", "כנגד", "בית", "המקדש", "שנאמר", "(דברי", "הימים", "ב", "ו,", "לב)", "והתפללו", "אל", "הבית", "הזה", "היה", "עומד", "בבית", "המקדש", "יכוין", "את", "לבו", "כנגד", "בית", "קדשי", "הקדשים", "שנאמר", "(מלכים", "א", "ח,", "לה)", "והתפללו", "אל", "המקום", "הזה", "היה", "עומד", "בבית", "קדשי", "הקדשים", "יכוין", "את", "לבו", "כנגד", "בית", "הכפורת", "היה", "עומד", "אחורי", "בית", "הכפורת", "יראה", "עצמו", "כאילו", "לפני", "הכפורת", "נמצא", "עומד", "במזרח", "מחזיר", "פניו", "למערב", "במערב", "מחזיר", "פניו", "למזרח", "בדרום", "מחזיר", "פניו", "לצפון", "בצפון", "מחזיר", "פניו", "לדרום", "נמצאו", "כל", "ישראל", "מכוונין", "את", "לבם", "למקום", "אחד"]
def paragraph10 : List String := ["א\"ר", "אבין", "ואיתימא", "ר'", "אבינא", "מאי", "קראה", "(שיר", "השירים", "ד,", "ד)", "כמגדל", "דויד", "צוארך", "בנוי", "לתלפיות", "תל", "שכל", "פיות", "פונים", "בו:"]
def paragraph11 : List String := ["אבוה", "דשמואל", "ולוי", "כי", "הוו", "בעו", "למיפק", "לאורחא", "הוו", "מקדמי", "ומצלי", "וכי", "הוה", "מטי", "זמן", "ק\"ש", "קרו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev focusToward (inLand inJerusalem : Bool) : Nat := if inJerusalem then 2 else if inLand then 1 else 0
abbrev prayBeforeShema (setOutEarly shemaTimeCome : Bool) := setOutEarly && !shemaTimeCome

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 146).take 3 = ["אבוה", "דשמואל", "ולוי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 148).take 2 = ["ולוי", "כי"]) else
  false

theorem textualCase  :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 3).take 6 = ["יכוין", "את", "לבו", "כנגד", "ארץ", "ישראל"]) ∧
    (focusToward false false = 0 ∧ focusToward true false = 1 ∧ focusToward true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 154).take 3 = ["הוו", "מקדמי", "ומצלי"]) ∧
    (prayBeforeShema true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FacingJerusalemAndPrayingEarly
