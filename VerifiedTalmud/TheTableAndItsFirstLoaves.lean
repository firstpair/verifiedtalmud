import VerifiedTalmud.Catalog
/-! 50a:15–16. Fix the first arrangement of the showbread on the new Table. The first component denotes inauguration, the second sanctification. The question suggests that the latter could occur on a weekday. Under the stated conditions both effects require Sabbath placement. The separate rule about the lamps does not enter this test. -/
namespace Talmud.TheTableAndItsFirstLoaves
open Catalog

def paragraph15 : List String := ["ולא", "את", "השלחן", "אלא", "בלחם", "הפנים", "בשבת:", "אלא", "בחול", "איחנוכי", "הוא", "דלא", "מחנך", "הא", "קדושי", "מיקדיש"]
def paragraph16 : List String := ["היא", "גופה", "קמ\"ל", "דחינוך", "וקידוש", "דשלחן", "בשבת", "הוא", "כדקתני", "סיפא", "ולא", "את", "המנורה", "אלא", "בשבעה", "נרותיה", "בין", "הערבים:"]

def words : List String := paragraph15 ++ paragraph16
abbrev effects1254 (sabbath : Bool) := (sabbath,sabbath)
abbrev proposal1254 (sabbath : Bool) := (sabbath,true)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 7 = ["ולא", "את", "השלחן", "אלא", "בלחם", "הפנים", "בשבת:"] ∧
     (words.drop 13).take 3 = ["הא", "קדושי", "מיקדיש"]) ∧
    (proposal1254 s ≠ effects1254 s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 19).take 5 = ["דחינוך", "וקידוש", "דשלחן", "בשבת", "הוא"]) ∧
    ((effects1254 s).2 = true ↔ (effects1254 s).1 = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheTableAndItsFirstLoaves
