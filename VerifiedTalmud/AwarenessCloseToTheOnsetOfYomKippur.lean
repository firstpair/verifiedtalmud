import VerifiedTalmud.Catalog
/-! 8a:19. Measure the time needed in the same units as the remaining interval. Any duration longer than the interval produces the case. When the duration fits within the day the latest feasible time is sunset minus that duration. The continuation on 8b rejects the proposed interim effect of the communal offering. -/
namespace Talmud.AwarenessCloseToTheOnsetOfYomKippur
open Catalog

def words : List String := ["לא", "צריכא", "דאתידע", "ליה", "סמוך", "לשקיעת", "החמה", "ס\"ד", "אמינא", "אדמייתי"]

abbrev feasible126 (learn duration sunset : Nat) := learn + duration ≤ sunset

theorem textualCase (t s d : Nat) :
    ((words.drop 0).take 7 = ["לא", "צריכא", "דאתידע", "ליה", "סמוך", "לשקיעת", "החמה"]) ∧
    (t < s → s - t < d → ¬ feasible126 t d s) := by
  refine ⟨by decide, ?_⟩
  unfold feasible126
  omega

theorem consequence (t d s : Nat) :
    ((words.drop 7).take 3 = ["ס\"ד", "אמינא", "אדמייתי"]) ∧
    (d ≤ s → (feasible126 t d s ↔ t ≤ s - d)) := by
  refine ⟨by decide, ?_⟩
  unfold feasible126
  omega

end Talmud.AwarenessCloseToTheOnsetOfYomKippur
