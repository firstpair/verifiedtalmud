import VerifiedTalmud.Catalog
/-! 2:6:1. INCIDENTS Model only the food explicitly delivered to each named recipient. -/
namespace Talmud.SukkahTasting
open Catalog

inductive Item where | dish | dates | water deriving DecidableEq
def received (p : Person) (i : Item) :=
  (p = «rabban-yochanan-b-zakkai» ∧ i = .dish) ∨ (p = «rabban-gamliel» ∧ (i = .dates ∨ i = .water))

theorem partition (i : Item) : received «rabban-yochanan-b-zakkai» i ↔ ¬received «rabban-gamliel» i := by
  cases i <;> unfold received <;> decide

theorem paired (p : Person) : (received p .dates ∧ received p .water) ↔ p = «rabban-gamliel» := by
  simp [received]

end Talmud.SukkahTasting
