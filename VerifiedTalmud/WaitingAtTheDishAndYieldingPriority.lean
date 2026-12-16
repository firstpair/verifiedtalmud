import VerifiedTalmud.Catalog
/-! 47a:6. Limit the two cases to the numbers explicitly compared. Two wait for each other while three are released from the requirement. Model actual deference under the stated permission. A recognized recipient and the bread breaker’s choice must coincide. -/
namespace Talmud.WaitingAtTheDishAndYieldingPriority
open Catalog

def words : List String := ["ת\"ר", "שנים", "ממתינין", "זה", "לזה", "בקערה", "שלשה", "אין", "ממתינין", "הבוצע", "הוא", "פושט", "ידו", "תחלה", "ואם", "בא", "לחלוק", "כבוד", "לרבו", "או", "למי", "שגדול", "הימנו", "הרשות", "בידו"]

abbrev wait153 (diners : Nat) := diners = 2
abbrev yield153 (teacher greater chooses : Bool) := (teacher || greater) && chooses

theorem textualCase  :
    ((words.drop 1).take 8 = ["שנים", "ממתינין", "זה", "לזה", "בקערה", "שלשה", "אין", "ממתינין"]) ∧
    (wait153 2 ∧ ¬ wait153 (2+1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t g c : Bool) :
    ((words.drop 9).take 5 = ["הבוצע", "הוא", "פושט", "ידו", "תחלה"] ∧
     (words.drop 16).take 9 = ["לחלוק", "כבוד", "לרבו", "או", "למי", "שגדול", "הימנו", "הרשות", "בידו"]) ∧
    (yield153 t g c = true ↔ (t = true ∨ g = true) ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> cases c <;> decide

end Talmud.WaitingAtTheDishAndYieldingPriority
