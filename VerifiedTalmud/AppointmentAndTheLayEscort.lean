import VerifiedTalmud.Catalog
/-! 66b:1–2. Limit the model to the qualifications in this baraita. The appointed escort retains the task in either circumstance. The text explicitly admits a non-priest for this task. Compare both candidates with the same appointment status. -/
namespace Talmud.AppointmentAndTheLayEscort
open Catalog

def paragraph1 : List String := ["שיהא", "מזומן", "עתי", "ואפילו", "בשבת", "עתי", "ואפי'", "בטומאה"]
def paragraph2 : List String := ["איש", "להכשיר", "את", "הזר", "פשיטא", "מהו", "דתימא", "כפרה", "כתיבא", "ביה", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev eligible150 (appointed _priest _sabbath _impure : Bool) := appointed

theorem textualCase (p s i : Bool) :
    ((words.drop 0).take 2 = ["שיהא", "מזומן"] ∧
     (words.drop 2).take 6 = ["עתי", "ואפילו", "בשבת", "עתי", "ואפי'", "בטומאה"]) ∧
    (eligible150 true p s i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases i <;> decide

theorem consequence (a s i : Bool) :
    ((words.drop 8).take 4 = ["איש", "להכשיר", "את", "הזר"] ∧
     (words.drop 15).take 4 = ["כפרה", "כתיבא", "ביה", "קמ\"ל"]) ∧
    (eligible150 a false s i = eligible150 a true s i ∧ eligible150 a false s i = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases i <;> decide

end Talmud.AppointmentAndTheLayEscort
