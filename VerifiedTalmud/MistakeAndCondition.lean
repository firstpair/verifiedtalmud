import VerifiedTalmud.Catalog

namespace Talmud.MistakeAndCondition
open Catalog
set_option autoImplicit false

def earlier (p : Person) (a b : Prop) := p=«rav-huna» ∧ ¬a ∧ b ∨ p=«rabbi-yochanan-b-napacha» ∧ a ∧ b

theorem unchanged (a b : Prop) (x : earlier «rav-huna» a b ∨ earlier «rabbi-yochanan-b-napacha» a b) : ((a ↔ b) ↔ earlier «rabbi-yochanan-b-napacha» a b) := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold earlier at *
  grind

theorem different (a b : Prop) : (earlier «rav-huna» a b ∨ earlier «rabbi-yochanan-b-napacha» a b) ↔ b := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold earlier at *
  grind

end Talmud.MistakeAndCondition
