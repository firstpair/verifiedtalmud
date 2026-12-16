import VerifiedTalmud.Catalog
/-! 5a:5–6. Count residents available for communal duties. One more makes the difference exactly when nine were already available. Compare only the direction of permitted shifts for Megilla reading and for the listed observances. Their only shared date is the date originally due. -/
namespace Talmud.TenAvailableResidentsAndTheCalendar
open Catalog

def paragraph5 : List String := ["מתני׳", "אי", "זו", "היא", "עיר", "גדולה", "כל", "שיש", "בה", "עשרה", "בטלנין", "פחות", "מכאן", "הרי", "זה", "כפר"]
def paragraph6 : List String := ["באלו", "אמרו", "מקדימין", "ולא", "מאחרין", "אבל", "זמן", "עצי", "כהנים", "ותשעה", "באב", "חגיגה", "והקהל", "מאחרין", "ולא", "מקדימין"]

def words : List String := paragraph5 ++ paragraph6
abbrev city146 (available : Nat) := 10 ≤ available
abbrev allowed146 (reading : Bool) (actual due : Nat) := if reading then actual ≤ due else due ≤ actual

theorem textualCase (n : Nat) :
    ((words.drop 9).take 7 = ["עשרה", "בטלנין", "פחות", "מכאן", "הרי", "זה", "כפר"]) ∧
    ((¬ city146 n ∧ city146 (n+1)) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold city146; omega

theorem consequence (a d : Nat) :
    ((words.drop 16).take 5 = ["באלו", "אמרו", "מקדימין", "ולא", "מאחרין"] ∧
     (words.drop 29).take 3 = ["מאחרין", "ולא", "מקדימין"]) ∧
    ((allowed146 true a d ∧ allowed146 false a d) ↔ a = d) := by
  refine ⟨by decide, ?_⟩
  simp [allowed146]; omega

end Talmud.TenAvailableResidentsAndTheCalendar
