import VerifiedTalmud.Catalog

namespace Talmud.BreadPerimeter
open Catalog
set_option autoImplicit false

def outsideWall (p : Person) (c j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬j ∨ p=«rabbi-shimon-b-lakish» ∧ ¬c

theorem nest (c j : Prop) (a : c → j) : (outsideWall «rabbi-yochanan-b-napacha» c j → outsideWall «rabbi-shimon-b-lakish» c j) ∧ ((outsideWall «rabbi-shimon-b-lakish» c j ∧ ¬ outsideWall «rabbi-yochanan-b-napacha» c j) ↔ ¬c ∧ j) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold outsideWall at *
  grind

theorem agreement (c j : Prop) (x : outsideWall «rabbi-yochanan-b-napacha» c j ↔ outsideWall «rabbi-shimon-b-lakish» c j) : (c ↔ j) ∧ ¬(¬c ∧ j) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold outsideWall at *
  grind

end Talmud.BreadPerimeter
