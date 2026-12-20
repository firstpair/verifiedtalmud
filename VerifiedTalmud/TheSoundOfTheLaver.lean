import VerifiedTalmud.Catalog
/-! 28a:14. Distinguish personal sight and sound from the wooden mechanism. The priest himself uses the firelight. Use the order in the report, with Ben Katin’s mechanism before completion of washing and handling the pan no earlier than washing. Hearing it need not mean that the pan has already been handled. -/
namespace Talmud.TheSoundOfTheLaver
open Catalog

def words : List String := ["אין", "אדם", "נכנס", "עמו", "ולא", "נר", "בידו", "אלא", "מהלך", "לאור", "המערכה", "לא", "היו", "רואין", "אותו"]
def context28bp1 : List String := ["ולא", "היו", "שומעין", "את", "קולו", "עד", "שהיו", "שומעין", "קול", "העץ", "שעשה", "בן", "קטין", "מוכני", "לכיור", "והן", "אומרים", "הגיע", "עת", "קידש", "ידיו", "ורגליו", "מן", "הכיור", "נטל", "מחתת", "הכסף", "ועלה", "לראש", "המזבח"]
def context28ap13 : List String := ["מי", "שזכה", "לתרום", "את", "המזבח", "הוא", "יתרום", "והם", "אומרים", "הוי", "זהיר", "שלא", "תגע", "בכלי", "עד", "שתקדש", "ידיך", "ורגליך", "מן", "הכיור", "והרי", "המחתה", "נתונה", "במקצוע", "בין", "הכבש", "למזבח", "במערבו", "של", "כבש"]


def signal (seen heard wheel : Bool) := seen || heard || wheel

def inPassage (p : Person) : Bool :=
  if p = «ben-qatin» then decide ((context28bp1.drop 10).take 3 = ["שעשה", "בן", "קטין"]) else
  false

theorem noAttendant (s h : Bool) :
    ((context28bp1.drop 5).take 5 = ["עד", "שהיו", "שומעין", "קול", "העץ"] ∧
     (words.drop 0).take 7 = ["אין", "אדם", "נכנס", "עמו", "ולא", "נר", "בידו"] ∧
     (words.drop 11).take 4 = ["לא", "היו", "רואין", "אותו"]) ∧
    (signal s h true ≠ signal s h false ↔ s = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem theReportedStage (sound washed pan : Nat) :
    (inPassage «ben-qatin» = true ∧
     (context28ap13.drop 14).take 6 = ["עד", "שתקדש", "ידיך", "ורגליך", "מן", "הכיור"] ∧
     (context28bp1.drop 17).take 7 = ["הגיע", "עת", "קידש", "ידיו", "ורגליו", "מן", "הכיור"] ∧
     (words.drop 7).take 4 = ["אלא", "מהלך", "לאור", "המערכה"]) ∧
    (sound < washed → washed ≤ pan → sound < pan ∧ pan ≠ sound) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheSoundOfTheLaver
