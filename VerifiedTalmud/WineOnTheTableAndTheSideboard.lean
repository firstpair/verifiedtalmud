import VerifiedTalmud.Catalog
/-! 69a:9. Hold the host’s absence fixed. Permission to pour extends the restriction to the sideboard, while the jug on the dining table is already restricted. Assume sequential opening, replacing the stopper and drying. Subtraction on natural numbers gives zero remaining time once the threshold is reached. -/
namespace Talmud.WineOnTheTableAndTheSideboard
open Catalog

def words : List String := ["היה", "אוכל", "עמו", "על", "השולחן", "והניח", "לגינין", "על", "השולחן", "ולגין", "על", "הדולבקי", "והניחו", "ויצא", "מה", "שעל", "השולחן", "אסור", "שעל", "הדולבקי", "מותר", "ואם", "אמר", "לו", "הוי", "מוזג", "ושותה", "אף", "שעל", "הדולבקי", "אסור", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות", "כדי", "שיפתח", "ויגוף", "ותיגוב:"]

abbrev barred1395 (main invited : Bool) := main || invited
abbrev exposed1395 (opening closing drying elapsed : Nat) := opening + closing + drying ≤ elapsed

theorem textualCase (m : Bool) :
    ((words.drop 14).take 7 = ["מה", "שעל", "השולחן", "אסור", "שעל", "הדולבקי", "מותר"] ∧
     (words.drop 21).take 10 = ["ואם", "אמר", "לו", "הוי", "מוזג", "ושותה", "אף", "שעל", "הדולבקי", "אסור"]) ∧
    (barred1395 m false ≠ barred1395 m true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b c t d : Nat) :
    ((words.drop 34).take 6 = ["סתומות", "מותרות", "כדי", "שיפתח", "ויגוף", "ותיגוב:"]) ∧
    (exposed1395 a b c (t+d) ↔ a+b+c-t ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold exposed1395
  omega

end Talmud.WineOnTheTableAndTheSideboard
