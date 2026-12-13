import VerifiedTalmud.Catalog
/-! 68a:10. Compare the explicitly discussed inspections only. Other evidence is held fixed. -/
namespace Talmud.FinalInspection
open Catalog

def words : List String := ["ור'", "יהודה", "אומר", "כל", "שלא", "הפרישה", "בטהרה", "מן", "המנחה", "ולמעלה", "הרי", "זו", "בחזקת", "טמאה", "וחכמים", "אומרים", "אפילו", "בשנים", "לנדתה", "בדקה", "ומצאה", "טהורה", "ובין", "השמשות", "לא", "הפרישה", "ולאחר", "זמן", "בדקה", "ומצאה", "טמאה", "הרי", "זו", "בחזקת", "טהורה"]

def named (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["יהודה", "אומר"]) else
  false
def evidence (strict secondDay late : Bool) := late || (!strict && secondDay)

theorem disagreement (s l : Bool) :
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 7).take 3 = ["מן", "המנחה", "ולמעלה"] ∧
    (words.drop 16).take 3 = ["אפילו", "בשנים", "לנדתה"] ∧
    (evidence true s l ≠ evidence false s l ↔ s = true ∧ l = false) := by
  cases s <;> cases l <;> decide

theorem case :
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 10).take 4 = ["הרי", "זו", "בחזקת", "טמאה"] ∧
    (words.drop 31).take 4 = ["הרי", "זו", "בחזקת", "טהורה"] ∧
    (evidence true true false = false ∧ evidence false true false = true) := by
  decide

end Talmud.FinalInspection
