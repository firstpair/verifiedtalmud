import VerifiedTalmud.Catalog

namespace Talmud.TertiaryReadings
open Catalog
set_option autoImplicit false

def reading (p : Person) (e t k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e ∧ t ∧ ¬k) ∨ (¬e ∧ ¬t ∧ k))

theorem opposed (e t k : Prop) (x : reading «rabbi-yochanan-b-napacha» e t k) : (t ↔ ¬k) ∧ ¬(t ∧ k) := by
  unfold reading at *
  grind

theorem choose (e t k : Prop) (x : reading «rabbi-yochanan-b-napacha» e t k) (a : ¬k) : e ∧ t ∧ ¬reading «rabbi-yochanan-b-napacha» False t k := by
  unfold reading at *
  grind

end Talmud.TertiaryReadings
