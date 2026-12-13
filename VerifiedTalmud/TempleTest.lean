import VerifiedTalmud.Catalog

namespace Talmud.TempleTest
open Catalog
set_option autoImplicit false

def rank (p : Person) (a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ a>b ∨ p=«rabbi-shimon-b-lakish» ∧ b>a

theorem opposed (a b : Nat) : ¬(rank «rabbi-yochanan-b-napacha» a b ∧ rank «rabbi-shimon-b-lakish» a b) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold rank at *
  grind

theorem criteria (a b x y : Nat) (h : rank «rabbi-yochanan-b-napacha» a b) (k : rank «rabbi-shimon-b-lakish» x y) : (a+x>b+y ↔ a-b>y-x) ∧ (a+x=b+y ↔ a-b=y-x) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold rank at *
  grind

end Talmud.TempleTest
