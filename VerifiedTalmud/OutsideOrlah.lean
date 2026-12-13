import VerifiedTalmud.Catalog

namespace Talmud.OutsideOrlah
open Catalog
set_option autoImplicit false

def classify (p : Person) (l s : Prop) := p=«shmuel-(amora)» ∧ l ∧ ¬s ∨ p=«rabbi-yochanan-b-napacha» ∧ s ∧ ¬l

theorem sources (l s : Prop) (x : classify «shmuel-(amora)» l s ∨ classify «rabbi-yochanan-b-napacha» l s) : (l ↔ ¬s) ∧ (l ↔ classify «shmuel-(amora)» l s) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold classify at *
  grind

theorem common (l s : Prop) (x : classify «shmuel-(amora)» l s ∨ classify «rabbi-yochanan-b-napacha» l s) : (l ∨ s) ∧ ¬(classify «shmuel-(amora)» l s ∧ classify «rabbi-yochanan-b-napacha» l s) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold classify at *
  grind

end Talmud.OutsideOrlah
