import VerifiedTalmud.Catalog
/-! 72b:1. The school of Rabbi Yannai on 72a places the timely circumcision on the preceding day by mistake. The other child’s delayed obligation cannot supply the missing ground. The existence of an outstanding timely obligation changes the assessment of the error. This does not authorize the delayed act itself. -/
namespace Talmud.AnOutstandingShabbatObligation
open Catalog

def words : List String := ["שלא", "נתנה", "שבת", "לדחות", "[וסיפא", "נתנה", "שבת", "לדחות", "אצלו]"]

abbrev override786 (dueToday alreadyDone _delayed : Bool) := dueToday && !alreadyDone

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["שלא", "נתנה", "שבת", "לדחות"]) ∧
    (override786 true true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t d : Bool) :
    ((words.drop 4).take 5 = ["[וסיפא", "נתנה", "שבת", "לדחות", "אצלו]"]) ∧
    (override786 t false d ≠ override786 t true d ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.AnOutstandingShabbatObligation
