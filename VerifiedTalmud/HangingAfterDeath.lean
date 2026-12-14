import VerifiedTalmud.Catalog
/-! 46b:2–3. Use instants for the death and the hanging. The verse puts death first, while the rejected order hangs first. A true flag marks a tree still attached to the ground, which would need cutting as well as burial. -/
namespace Talmud.HangingAfterDeath
open Catalog

def paragraph2 : List String := ["גמ׳", "תנו", "רבנן", "אילו", "נאמר", "חטא", "ותלית", "הייתי", "אומר", "תולין", "אותו", "ואחר", "כך", "ממיתין", "אותו", "כדרך", "שהמלכות", "עושה", "תלמוד", "לומר", "(דברים", "כא,", "כב)", "והומת", "ותלית", "ממיתין", "אותו", "ואח\"כ", "תולין", "אותו", "הא", "כיצד", "משהין", "אותו", "עד", "סמוך", "לשקיעת", "החמה", "וגומרין", "את", "דינו", "וממיתין", "אותו", "ואח\"כ", "תולין", "אותו", "אחד", "קושר", "ואחד", "מתיר", "כדי", "לקיים", "מצות", "תלייה"]
def paragraph3 : List String := ["ת\"ר", "(דברים", "כא,", "כב)", "עץ", "שומע", "אני", "בין", "בתלוש", "בין", "במחובר", "ת\"ל", "(דברים", "כא,", "כג)", "כי", "קבר", "מי", "שאינו", "מחוסר", "אלא", "קבורה", "יצא", "זה", "שמחוסר", "קציצה", "וקבורה"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitPost (attached : Bool) := !attached

theorem textualCase (d h : Nat) :
    ((words.drop 9).take 9 = ["תולין", "אותו", "ואחר", "כך", "ממיתין", "אותו", "כדרך", "שהמלכות", "עושה"]) ∧
    (d < h → ¬ (h ≤ d)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    ((words.drop 76).take 5 = ["יצא", "זה", "שמחוסר", "קציצה", "וקבורה"]) ∧
    (fitPost a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HangingAfterDeath
