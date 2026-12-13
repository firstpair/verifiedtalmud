import VerifiedTalmud.Catalog

namespace Talmud.AtonementTable
open Catalog
set_option autoImplicit false

def referent (p : Person) (t a : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ (a ↔ t)

theorem change (t u : Prop) (x : referent «rabbi-yochanan-b-napacha» t True) (y : referent «rabbi-shimon-b-lakish» u False) : t ∧ ¬u ∧ ¬(t ↔ u) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold referent at *
  grind

theorem consistent (t a : Prop) (x : referent «rabbi-shimon-b-lakish» t a) : referent «rabbi-yochanan-b-napacha» (¬t) (¬a) ∧ ¬referent «rabbi-yochanan-b-napacha» t (¬a) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold referent at *
  grind

end Talmud.AtonementTable
