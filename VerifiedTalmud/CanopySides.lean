import VerifiedTalmud.Catalog

namespace Talmud.CanopySides
open Catalog
set_option autoImplicit false

def cover (p : Person) (a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (4≤a ∧ 4≤b)

theorem sum (a b : Nat) (x : cover «rabbi-yochanan-b-napacha» a b) : 8≤a+b ∧ (a+b=8 ↔ a=b ∧ a=4) := by
  unfold cover at *
  grind

theorem trade (a b k : Nat) (x : cover «rabbi-yochanan-b-napacha» a b) : (cover «rabbi-yochanan-b-napacha» (a+k) (b-k) ↔ 4+k≤b) ∧ ¬cover «rabbi-yochanan-b-napacha» (a+b) 0 := by
  unfold cover at *
  grind

end Talmud.CanopySides
