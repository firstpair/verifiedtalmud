import VerifiedTalmud.Catalog
/-! 36a:8–9. The flags mark that the hornet crossed and that it stood on the bank. The baraita: it did not cross; one that crossed did not act from the bank. Same model. It stood on the bank of the Jordan and cast its venom from there. -/
namespace Talmud.HornetOnTheBankOfTheJordan
open Catalog

def paragraph8 : List String := ["תנא", "צרעה", "לא", "עברה", "עמהם", "ולא", "והא", "כתיב", "(שמות", "כג,", "כח)", "ושלחתי", "את", "הצרעה", "לפניך"]
def paragraph9 : List String := ["אמר", "ר'", "שמעון", "בן", "לקיש", "על", "שפת", "ירדן", "עמדה", "וזרקה", "בהן", "מרה", "וסימתה", "עיניהן", "מלמעלה", "וסירסתן", "מלמטה", "שנאמר", "(עמוס", "ב,", "ט)", "ואנכי", "השמדתי", "את", "האמורי", "מפניהם", "אשר", "כגובה", "ארזים", "גבהו", "וחסון", "הוא", "כאלונים", "ואשמיד", "פריו", "ממעל", "ושרשיו", "מתחת", "וגו'"]

def words : List String := paragraph8 ++ paragraph9
abbrev actedFromBank (crossed stoodOnBank : Bool) : Bool := !crossed && stoodOnBank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 4 = ["צרעה", "לא", "עברה", "עמהם"]) ∧
    (actedFromBank true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 4 = ["על", "שפת", "ירדן", "עמדה"]) ∧
    (actedFromBank false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HornetOnTheBankOfTheJordan
