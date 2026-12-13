import VerifiedTalmud.Catalog

namespace Talmud.LampSkills
open Catalog
set_option autoImplicit false

def illumination (p : Person) (s c : Prop) := p=«shmuel-(amora)» ∧ s ∨ p=«rabbi-yochanan-b-napacha» ∧ c

theorem divergence (s c : Prop) : (¬(illumination «shmuel-(amora)» s c ↔ illumination «rabbi-yochanan-b-napacha» s c)) ↔ s ∧ ¬c ∨ c ∧ ¬s := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold illumination at *
  grind

theorem ordered (s c : Prop) (h : s → c) : (illumination «shmuel-(amora)» s c → illumination «rabbi-yochanan-b-napacha» s c) ∧ (¬illumination «rabbi-yochanan-b-napacha» s c → ¬illumination «shmuel-(amora)» s c) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold illumination at *
  grind

end Talmud.LampSkills
