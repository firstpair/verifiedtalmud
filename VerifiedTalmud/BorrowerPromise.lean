import VerifiedTalmud.Catalog
/-! 34a:11. The second version of Rav Pappa’s ruling. Payment includes the commitment stage. -/
namespace Talmud.BorrowerPromise
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "רב", "פפא", "שואל", "נמי", "כיון", "שאמר", "הריני", "משלם", "מקני", "ליה", "כפילא", "דאי", "בעי", "פטר", "נפשיה", "במתה", "מחמת", "מלאכה", "אמר", "ליה", "רב", "זביד", "הכי", "אמר", "אביי", "שואל", "עד", "שישלם", "מאי", "טעמא", "הואיל", "וכל", "הנאה", "שלו", "בדיבורא", "לא", "מקני", "ליה", "כפילא"]

inductive Stage where | silent | promised | paid deriving DecidableEq
open Stage
def receives (p : Person) (s : Stage) :=
  if p = «rav-pappa» then decide (s ≠ silent) else decide (p = «abaye») && decide (s = paid)
def report (p : Person) (s : Stage) := if p = «rav-zevid» then receives «abaye» s else false
theorem dispute (s : Stage) : receives «rav-pappa» s ≠ report «rav-zevid» s ↔ s = promised := by cases s <;> decide
theorem implication (s : Stage) (h : receives «abaye» s = true) : receives «rav-pappa» s = true := by
  cases s <;> simp_all [receives]
theorem transmission : report «rav-zevid» promised = receives «abaye» promised ∧
    (words.drop 9).take 2 = ["הריני","משלם"] ∧ (words.drop 29).take 2 = ["עד","שישלם"] := by decide

end Talmud.BorrowerPromise
