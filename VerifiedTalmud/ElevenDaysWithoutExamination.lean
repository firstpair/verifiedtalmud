import VerifiedTalmud.Catalog
/-! 39a:4–5. The first flag marks the eleven days of ziva, the second the days of menstruation. During the eleven days she needs no examination. The latter clause speaks of the days of menstruation, when an examination is required; outside them it is not. -/
namespace Talmud.ElevenDaysWithoutExamination
open Catalog

def paragraph4 : List String := ["גמ׳", "למאי", "הלכתא", "אמר", "רב", "יהודה", "לומר", "שאינה", "צריכה", "בדיקה", "והא", "מדקתני", "סיפא", "ישבה", "ולא", "בדקה", "מכלל", "דלכתחלה", "בעיא", "בדיקה"]
def paragraph5 : List String := ["סיפא", "אתאן", "לימי", "נדה", "וה\"ק", "כל", "י\"א", "בחזקת", "טהרה", "ולא", "בעיא", "בדיקה", "אבל", "בימי", "נדתה", "בעיא", "בדיקה", "ישבה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsExam (zivaDays menstrualDays : Bool) : Bool := !zivaDays && menstrualDays

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["לומר", "שאינה", "צריכה", "בדיקה"]) ∧
    (needsExam true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 32).take 5 = ["אבל", "בימי", "נדתה", "בעיא", "בדיקה"]) ∧
    (needsExam false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ElevenDaysWithoutExamination
