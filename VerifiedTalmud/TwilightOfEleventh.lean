import VerifiedTalmud.Catalog
/-! 53b:14–18. Doubt. Fix the clever. -/
namespace Talmud.TwilightOfEleventh
open Catalog

def paragraph14 : List String := ["א\"ל", "מכלל", "דכתמים", "צריכין", "הפסקת", "טהרה", "א\"ל", "אין", "והא", "זימנין", "סגיאין", "בעא", "מינך", "ולא", "אמרת", "ולא", "מידי", "דלמא", "אגב", "שיטפך", "אתיא", "לך", "א\"ל", "אין", "אגב", "שיטפאי", "אתיא", "לי"]
def paragraph15 : List String := ["מתני׳", "הרואה", "יום", "י\"א", "בין", "השמשות", "תחלת", "נדה", "וסוף", "נדה", "תחלת", "זיבה", "וסוף", "זיבה"]
def paragraph16 : List String := ["יום", "ארבעים", "לזכר", "ויום", "שמונים", "לנקבה", "בין", "השמשות", "לכולן", "הרי", "אלו", "טועות"]
def paragraph17 : List String := ["א\"ר", "יהושע", "עד", "שאתם", "מתקנים", "את", "השוטות", "באו", "ותקנו", "את", "הפקחות"]
def paragraph18 : List String := ["גמ׳", "תחלת", "נדה", "וסוף", "נדה", "תחלת", "נדה", "וסוף", "זיבה", "היא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev confused5017 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 54).take 2 = ["א\"ר", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 5 = ["הרואה", "יום", "י\"א", "בין", "השמשות"]) ∧
    (confused5017 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 56).take 9 = ["עד", "שאתם", "מתקנים", "את", "השוטות", "באו", "ותקנו", "את", "הפקחות"]) ∧
    (confused5017 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwilightOfEleventh
