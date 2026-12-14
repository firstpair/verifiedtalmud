import VerifiedTalmud.Catalog

namespace Talmud.PietyAndHumilityRanks
open Catalog
set_option autoImplicit false

def order (p : Person) (f h : Nat) := (p=«rabbi-pinchas-b-yair» ∧ h<f) ∨ (p=«rabbi-yehoshua-b-levi» ∧ f<h)

theorem opposed (f h : Nat) : (order «rabbi-pinchas-b-yair» f h ∨ order «rabbi-yehoshua-b-levi» f h) ↔ f≠h := by
  have distinct : «rabbi-pinchas-b-yair» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold order at *
  grind

theorem sequence (f h : Nat) (x : order «rabbi-pinchas-b-yair» f h) : ¬(f≤h) ∧ order «rabbi-yehoshua-b-levi» h f := by
  have distinct : «rabbi-pinchas-b-yair» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold order at *
  grind

end Talmud.PietyAndHumilityRanks
