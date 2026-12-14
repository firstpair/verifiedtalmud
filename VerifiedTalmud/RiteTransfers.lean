import VerifiedTalmud.Catalog

namespace Talmud.RiteTransfers
open Catalog
set_option autoImplicit false

def position (p : Person) (t i : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ t ∧ i ∨ p=«rabbi-shimon-b-lakish» ∧ ¬t ∧ ¬i)

theorem joint (t i : Prop) (x : position «rabbi-yochanan-b-napacha» t i ∨ position «rabbi-shimon-b-lakish» t i) : (t ↔ i) ∧ ((t ∧ i) ↔ position «rabbi-yochanan-b-napacha» t i) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold position at *
  grind

theorem mixed (t i : Prop) (x : ¬(t ∧ i)) : (¬position «rabbi-shimon-b-lakish» t i ↔ (t ↔ ¬i)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold position at *
  grind

end Talmud.RiteTransfers
