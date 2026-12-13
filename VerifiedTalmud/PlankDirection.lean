import VerifiedTalmud.Catalog

namespace Talmud.PlankDirection
open Catalog
set_option autoImplicit false

def valid (p : Person) (l : Prop) := p=«rabbi-yochanan-b-napacha» ∨ (p=«shmuel-(amora)» ∧ ¬l)

theorem dispute (l : Prop) : (valid «rabbi-yochanan-b-napacha» l ∧ ¬valid «shmuel-(amora)» l) ↔ l := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold valid at *
  grind

theorem rotation (l : Prop) : (valid «shmuel-(amora)» l ↔ ¬valid «shmuel-(amora)» (¬l)) ∧ (valid «rabbi-yochanan-b-napacha» l ↔ valid «rabbi-yochanan-b-napacha» (¬l)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold valid at *
  grind

end Talmud.PlankDirection
