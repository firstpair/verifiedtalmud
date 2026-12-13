import VerifiedTalmud.Catalog

namespace Talmud.StumbleInference
open Catalog
set_option autoImplicit false

def comparison (p : Person) (v a u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v ∧ ¬a ∨ ¬v ∧ ¬(a ∧ u))

theorem gap (a u : Prop) : (comparison «rabbi-yochanan-b-napacha» False a u ∧ ¬ comparison «rabbi-yochanan-b-napacha» True a u) ↔ a ∧ ¬u := by
  unfold comparison at *
  grind

theorem accident (a : Prop) : (comparison «rabbi-yochanan-b-napacha» False a True ↔ comparison «rabbi-yochanan-b-napacha» True a True) ∧ (comparison «rabbi-yochanan-b-napacha» False a False ↔ True) := by
  unfold comparison at *
  grind

end Talmud.StumbleInference
