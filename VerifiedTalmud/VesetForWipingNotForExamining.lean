import VerifiedTalmud.Catalog
/-! 14b:14–15. The first flag marks blood found within the period, the second a cloth used to wipe after intercourse. The period is like the attendant and the witness at the doorpost: as the one leaves the other enters; blood found on her wiping cloth within it makes both impure. The period was stated for external wiping, not for an examination, so an examination within it does not make both impure. -/
namespace Talmud.VesetForWipingNotForExamining
open Catalog

def paragraph14 : List String := ["נמצא", "על", "שלה", "אותיום", "טמאין", "וכו'", "ת\"ר", "איזהו", "שיעור", "וסת", "משל", "לשמש", "ועד", "שעומדין", "בצד", "המשקוף", "ביציאת", "שמש", "נכנס", "עד"]
def paragraph15 : List String := ["הוי", "וסת", "שאמרו", "לקינוח", "אבל", "לא", "לבדיקה"]

def words : List String := paragraph14 ++ paragraph15
abbrev bothImpure (withinVeset wiping : Bool) : Bool := withinVeset && wiping

theorem textualCase (w : Bool) :
    ((words.drop 10).take 6 = ["משל", "לשמש", "ועד", "שעומדין", "בצד", "המשקוף"]) ∧
    (bothImpure true true = true ∧ bothImpure false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 20).take 7 = ["הוי", "וסת", "שאמרו", "לקינוח", "אבל", "לא", "לבדיקה"]) ∧
    (bothImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesetForWipingNotForExamining
