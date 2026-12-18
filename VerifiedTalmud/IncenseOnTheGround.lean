import VerifiedTalmud.Catalog
/-! 18b:1. The flag says whether it was set on the ground. On the ground. -/
namespace Talmud.IncenseOnTheGround
open Catalog

def words : List String := ["מוגמר", "וגפרית", "מ\"ט", "שרו", "ב\"ש", "התם", "מנח", "אארעא", "גיגית", "ונר", "וקדרה", "ושפוד", "מ\"ט", "שרו", "ב\"ש", "דמפקר", "להו", "אפקורי"]

abbrev permitted2690 (onGround : Bool) : Bool := onGround

theorem textualCase  :
    ((words.drop 0).take 5 = ["מוגמר", "וגפרית", "מ\"ט", "שרו", "ב\"ש"]) ∧
    (permitted2690 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["התם", "מנח", "אארעא"]) ∧
    (permitted2690 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseOnTheGround
