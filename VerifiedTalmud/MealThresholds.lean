import VerifiedTalmud.Catalog

namespace Talmud.MealThresholds
open Catalog
set_option autoImplicit false

def measure (p : Person) (o e x : Nat) := (p=«rabbi-meir» ∧ o≤x) ∨ (p=«rabbi-yehudah-b-ilai» ∧ e≤x)

theorem interval (o e x : Nat) : (measure «rabbi-meir» o e x ∧ ¬measure «rabbi-yehudah-b-ilai» o e x) ↔ o≤x ∧ x<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold measure at *
  grind

theorem promotion (o e x : Nat) (s : o≤e) (h : measure «rabbi-yehudah-b-ilai» o e x) : measure «rabbi-meir» o e x ∧ measure «rabbi-meir» o e (x+1) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold measure at *
  grind

end Talmud.MealThresholds
