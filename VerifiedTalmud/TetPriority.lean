import VerifiedTalmud.Catalog

namespace Talmud.TetPriority
open Catalog
set_option autoImplicit false

def test (p : Person) (g b : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (g<b)

theorem later (g b k : Nat) (x : test «rabbi-yehoshua-b-hananyah» g b) (h : b≤k) : test «rabbi-yehoshua-b-hananyah» g k ∧ ¬test «rabbi-yehoshua-b-hananyah» k g := by
  unfold test at *
  grind

theorem failure (g b n : Nat) (x : test «rabbi-yehoshua-b-hananyah» g b) : ¬(test «rabbi-yehoshua-b-hananyah» g n ∧ test «rabbi-yehoshua-b-hananyah» g b) ↔ n≤g := by
  unfold test at *
  grind

end Talmud.TetPriority
