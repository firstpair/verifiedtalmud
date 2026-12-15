import VerifiedTalmud.Catalog
/-! 68a:8–10. Assume no door is already open. For an entrance other than the proposed route, compare no selection with an effective prior selection. Compare a valid designation made before death or after death. Other means a doorway distinct from the selected route. -/
namespace Talmud.WhenAnExitIsChosen
open Catalog

def paragraph8 : List String := ["דתנן", "המת", "בבית", "ולו", "פתחים", "הרבה", "כולן", "טמאין"]
def paragraph9 : List String := ["נפתח", "אחד", "מהן", "הוא", "טמא", "וכולן", "טהורין", "חישב", "להוציאו", "באחד", "מהן", "או", "בחלון", "שיש", "בו", "ארבעה", "על", "ארבעה", "מציל", "על", "כל", "הפתחים", "כולן"]
def paragraph10 : List String := ["בית", "שמאי", "אומרים", "והוא", "שחישב", "עד", "שלא", "ימות", "המת", "וב\"ה", "אומרים", "אף", "משימות", "המת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev exposed (chosen other before hillel : Bool) := !(chosen && other && (before || hillel))

theorem textualCase (h : Bool) :
    ((words.drop 1).take 7 = ["המת", "בבית", "ולו", "פתחים", "הרבה", "כולן", "טמאין"] ∧
     (words.drop 15).take 11 = ["חישב", "להוציאו", "באחד", "מהן", "או", "בחלון", "שיש", "בו", "ארבעה", "על", "ארבעה"]) ∧
    (exposed false true true h = true ∧ exposed true true true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o b : Bool) :
    ((words.drop 31).take 14 = ["בית", "שמאי", "אומרים", "והוא", "שחישב", "עד", "שלא", "ימות", "המת", "וב\"ה", "אומרים", "אף", "משימות", "המת"]) ∧
    (exposed true o b false ≠ exposed true o b true ↔ o = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.WhenAnExitIsChosen
