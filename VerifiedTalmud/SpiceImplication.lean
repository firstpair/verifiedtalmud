import VerifiedTalmud.Catalog

namespace Talmud.SpiceImplication
open Catalog
set_option autoImplicit false

def spice (p : Person) (t i : Prop) := p=«rabbi-akiva» ∧ t ∧ ¬i ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬t ∧ i

theorem objection (t i : Prop) (x : spice «rabbi-akiva» t i ∨ spice «rabbi-yochanan-b-napacha» t i) : ((t → i) ↔ spice «rabbi-yochanan-b-napacha» t i) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold spice at *
  grind

theorem missing (t i : Prop) : (¬spice «rabbi-akiva» t i ∧ ¬spice «rabbi-yochanan-b-napacha» t i) ↔ (t ↔ i) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold spice at *
  grind

end Talmud.SpiceImplication
