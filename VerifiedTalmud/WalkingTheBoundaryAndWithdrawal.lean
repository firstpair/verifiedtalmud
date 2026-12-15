import VerifiedTalmud.Catalog
/-! 93a:1. Fix the disputed title and measure time relative to the first act of possession. Use discrete times to compare the instant before that act with the act itself. -/
namespace Talmud.WalkingTheBoundaryAndWithdrawal
open Catalog

def words : List String := ["עסיקין", "עד", "שלא", "החזיק", "בה", "יכול", "לחזור", "בו", "משהחזיק", "בה", "אינו", "יכול", "לחזור", "בו", "משום", "דאמר", "ליה", "חייתא", "דקיטרי", "סברת", "וקבילת", "ומאימת", "מחזיק", "בה", "מכי", "דייש", "אמצרי"]

abbrev withdraw (boundary now : Nat) := now < boundary

theorem textualCase (s t b : Nat) :
    ((words.drop 1).take 13 = ["עד", "שלא", "החזיק", "בה", "יכול", "לחזור", "בו", "משהחזיק", "בה", "אינו", "יכול", "לחזור", "בו"]) ∧
    (s ≤ t → ¬ withdraw b s → ¬ withdraw b t) := by
  refine ⟨by decide, ?_⟩
  unfold withdraw; omega

theorem consequence (n : Nat) :
    ((words.drop 21).take 6 = ["ומאימת", "מחזיק", "בה", "מכי", "דייש", "אמצרי"]) ∧
    (withdraw (n+1) n ∧ ¬ withdraw (n+1) (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold withdraw; omega

end Talmud.WalkingTheBoundaryAndWithdrawal
