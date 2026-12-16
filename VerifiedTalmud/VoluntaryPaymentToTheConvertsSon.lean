import VerifiedTalmud.Catalog
/-! 17b:18–19. In this loan case the first field denotes enforceable inheritance and the second approval of voluntary payment. Neither applies for sons who converted with their father. Fix conception before conversion. The continuation on 18a approves voluntary payment when the mother converted before birth without creating paternal inheritance. -/
namespace Talmud.VoluntaryPaymentToTheConvertsSon
open Catalog

def paragraph18 : List String := ["עובד", "כוכבים", "את", "הגר", "וגר", "את", "הגר", "אינו", "לא", "מדברי", "תורה", "ולא", "מדברי", "סופרים", "דתנן", "לוה", "מעות", "מן", "הגר", "שנתגיירו", "בניו", "עמו", "לא", "יחזיר", "לבניו", "ואם", "החזיר", "אין", "רוח", "חכמים", "נוחה", "הימנו"]
def paragraph19 : List String := ["והתניא", "רוח", "חכמים", "נוחה", "הימנו", "לא", "קשיא", "כאן", "שהורתו", "ולידתו", "שלא", "בקדושה"]

def words : List String := paragraph18 ++ paragraph19
abbrev repay260 (birthAfter : Bool) := (false, birthAfter)

theorem textualCase  :
    ((words.drop 7).take 7 = ["אינו", "לא", "מדברי", "תורה", "ולא", "מדברי", "סופרים"] ∧
     (words.drop 22).take 10 = ["לא", "יחזיר", "לבניו", "ואם", "החזיר", "אין", "רוח", "חכמים", "נוחה", "הימנו"]) ∧
    (repay260 false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 32).take 5 = ["והתניא", "רוח", "חכמים", "נוחה", "הימנו"] ∧
     (words.drop 39).take 5 = ["כאן", "שהורתו", "ולידתו", "שלא", "בקדושה"]) ∧
    (repay260 b = (false,true) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VoluntaryPaymentToTheConvertsSon
