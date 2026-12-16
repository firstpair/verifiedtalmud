import VerifiedTalmud.Catalog
/-! 79b:2. The reply reads the first clause as a quantity of material sufficient to write a mezuza. No finished scroll is required. Measure both capacities in the same units. The shortest phylactery passage governs parchment. No ordering of passage lengths is presupposed. -/
namespace Talmud.TwoWritingSurfacesAndTheirMeasures
open Catalog

def words : List String := ["והא", "מדקתני", "סיפא", "קלף", "כדי", "לכתוב", "עליו", "פרשה", "קטנה", "שבתפילין", "שהיא", "שמע", "ישראל", "מכלל", "דרישא", "במזוזה", "עצמה", "עסקינן", "הכי", "קתני", "קלף", "ודוכסוסטוס", "שיעורן", "בכמה", "דוכסוסטוס", "כדי", "לכתוב", "עליו", "מזוזה", "קלף", "כדי", "לכתוב", "עליו", "פרשה", "קטנה", "שבתפילין", "שהיא", "שמע", "ישראל:"]

abbrev enough247 (parchment : Bool) (capacity shema mezuzah : Nat) := (if parchment then shema else mezuzah) ≤ capacity

theorem textualCase (c s m : Nat) :
    ((words.drop 24).take 5 = ["דוכסוסטוס", "כדי", "לכתוב", "עליו", "מזוזה"]) ∧
    (enough247 false c s m ↔ m ≤ c) := by
  refine ⟨by decide, ?_⟩
  simp [enough247]

theorem consequence (c s m : Nat) :
    ((words.drop 29).take 10 = ["קלף", "כדי", "לכתוב", "עליו", "פרשה", "קטנה", "שבתפילין", "שהיא", "שמע", "ישראל:"]) ∧
    ((enough247 true c s m ∧ ¬ enough247 false c s m) ↔ s ≤ c ∧ c < m) := by
  refine ⟨by decide, ?_⟩
  simp [enough247]

end Talmud.TwoWritingSurfacesAndTheirMeasures
