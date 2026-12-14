import VerifiedTalmud.Catalog

namespace Talmud.DocumentWitnessWeight
open Catalog
set_option autoImplicit false

def test (p : Person) (w s a : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ((a=1 ∨ a=2) ∧ 2≤w+a-1 ∧ 2≤s)

theorem single (a : Nat) : test «rabbi-yochanan-b-napacha» 1 2 a ↔ a=2 := by
  unfold test at *
  grind

theorem independent (w a : Nat) (x : test «rabbi-yochanan-b-napacha» w 2 a) : 0<w ∧ ¬(test «rabbi-yochanan-b-napacha» (w+1) 1 a) := by
  unfold test at *
  grind

end Talmud.DocumentWitnessWeight
