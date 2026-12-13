import VerifiedTalmud.Catalog

namespace Talmud.BirthException
open Catalog
set_option autoImplicit false

def answer (p : Person) (c s u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c → ¬s) ∧ s ∧ (c ∨ u))

theorem standing (c s u : Prop) (x : answer «rabbi-yochanan-b-napacha» c s u) : u ∧ ¬c := by
  unfold answer at *
  grind

theorem alternative (c u : Prop) : (¬ answer «rabbi-yochanan-b-napacha» c True u ∧ u) ↔ c ∧ u := by
  unfold answer at *
  grind

end Talmud.BirthException
