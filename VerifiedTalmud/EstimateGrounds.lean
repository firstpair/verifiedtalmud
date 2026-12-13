import VerifiedTalmud.Catalog

namespace Talmud.EstimateGrounds
open Catalog
set_option autoImplicit false

def reply (p : Person) (z t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (z ∨ t ∨ r)

theorem alternatives (z t r : Prop) (a : reply «rabbi-yochanan-b-napacha» z t r) (b : ¬z) : t ∨ r := by
  unfold reply at *
  grind

theorem isolate (z t r : Prop) (h : reply «rabbi-yochanan-b-napacha» z t r) : ¬reply «rabbi-yochanan-b-napacha» False t r ↔ z ∧ ¬t ∧ ¬r := by
  unfold reply at *
  grind

end Talmud.EstimateGrounds
