import VerifiedTalmud.Catalog

namespace Talmud.NewNight
open Catalog
set_option autoImplicit false

def constraints (p : Person) (e n v : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ (v → e)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (v → n))

theorem independent (e n : Prop) : (constraints «rabbi-yochanan-b-napacha» e n True ∧ ¬constraints «rabbi-shimon-b-lakish» e n True) ↔ e ∧ ¬n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold constraints at *
  grind

theorem joint (e n v : Prop) (h : constraints «rabbi-yochanan-b-napacha» e n v) (j : constraints «rabbi-shimon-b-lakish» e n v) : ((¬e ∨ ¬n) → ¬v) ∧ (constraints «rabbi-shimon-b-lakish» False True True ∧ ¬constraints «rabbi-yochanan-b-napacha» False True True) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold constraints at *
  grind

end Talmud.NewNight
