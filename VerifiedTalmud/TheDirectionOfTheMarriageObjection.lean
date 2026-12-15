import VerifiedTalmud.Catalog
/-! 14a:15–17. Model this objection only. The prohibition attributed to the reverse direction does not create the same status. Fix the reported absence of blanket avoidance and leave the subsequent resolution open. -/
namespace Talmud.TheDirectionOfTheMarriageObjection
open Catalog

def paragraph15 : List String := ["ת\"ש", "אע\"פ", "שאלו", "אוסרים", "ואלו", "מתירים", "לא", "נמנעו", "ב\"ש", "מלישא", "נשים", "מב\"ה", "ולא", "ב\"ה", "מב\"ש", "אי", "אמרת", "בשלמא", "לא", "עשו", "משום", "הכי", "לא", "נמנעו", "אלא", "אי", "אמרת", "עשו", "אמאי", "לא", "נמנעו"]
def paragraph16 : List String := ["בשלמא", "ב\"ש", "מב\"ה", "לא", "נמנעו", "דבני", "חייבי", "לאוין", "נינהו"]
def paragraph17 : List String := ["אלא", "ב\"ה", "מבית", "שמאי", "אמאי", "לא", "נמנעו", "בני", "חייבי", "כריתות", "ממזרים", "נינהו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev lineageConcern (acted hillelReceiving : Bool) := acted && hillelReceiving
abbrev unexplained (acted hillelReceiving refrained : Bool) := lineageConcern acted hillelReceiving && !refrained

theorem textualCase (h : Bool) :
    ((words.drop 31).take 9 = ["בשלמא", "ב\"ש", "מב\"ה", "לא", "נמנעו", "דבני", "חייבי", "לאוין", "נינהו"] ∧
     (words.drop 47).take 5 = ["בני", "חייבי", "כריתות", "ממזרים", "נינהו"]) ∧
    (lineageConcern true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 9 = ["אי", "אמרת", "בשלמא", "לא", "עשו", "משום", "הכי", "לא", "נמנעו"] ∧
     (words.drop 40).take 7 = ["אלא", "ב\"ה", "מבית", "שמאי", "אמאי", "לא", "נמנעו"]) ∧
    (unexplained a true false ≠ unexplained a false false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheDirectionOfTheMarriageObjection
