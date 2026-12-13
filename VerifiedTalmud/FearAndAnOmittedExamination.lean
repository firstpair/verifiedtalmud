import VerifiedTalmud.Catalog
/-! 9a:6. The inference from Rabbi Meir’s case compares rulings with and without fear while keeping the expected time and lack of examination fixed. Within that comparison fear is decisive. The two fear conditions distinguish the stated exception only if the time has arrived and no examination occurred. Other cases lie outside this comparison. -/
namespace Talmud.FearAndAnOmittedExamination
open Catalog

def words : List String := ["א\"ל", "תניתוה", "רבי", "מאיר", "אומר", "אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה", "שחרדה", "מסלקת", "את", "הדמים", "טעמא", "דאיכא", "חרדה", "הא", "ליכא", "חרדה", "והגיע", "וסתה", "ולא", "בדקה", "טמאה"]

def exceptionCase (timeDue unchecked fear : Bool) := timeDue && unchecked && fear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 9 = ["אם", "היתה", "במחבא", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "טהורה"] ∧
     (words.drop 21).take 8 = ["הא", "ליכא", "חרדה", "והגיע", "וסתה", "ולא", "בדקה", "טמאה"]) ∧
    (exceptionCase true true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 5 = ["והגיע", "שעת", "וסתה", "ולא", "בדקה"] ∧
     (words.drop 18).take 3 = ["טעמא", "דאיכא", "חרדה"]) ∧
    (exceptionCase t u true ≠ exceptionCase t u false ↔ t = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases u <;> decide

end Talmud.FearAndAnOmittedExamination
