import VerifiedTalmud.Catalog

namespace Talmud.FlavorOrder
open Catalog
set_option autoImplicit false

def flavor (p : Person) (i d : Prop) := p=«rabbi-shimon-b-lakish» ∧ (d ↔ i) ∨ p=«rabbi-yochanan-b-napacha» ∧ d

theorem identify (i d : Prop) (x : flavor «rabbi-shimon-b-lakish» i d ∨ flavor «rabbi-yochanan-b-napacha» i d) (q : ¬d) : ¬i ∧ flavor «rabbi-shimon-b-lakish» i d ∧ ¬flavor «rabbi-yochanan-b-napacha» i d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold flavor at *
  grind

theorem separate (i d : Prop) : (flavor «rabbi-shimon-b-lakish» i d ∧ flavor «rabbi-yochanan-b-napacha» i d) ↔ i ∧ d := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold flavor at *
  grind

end Talmud.FlavorOrder
