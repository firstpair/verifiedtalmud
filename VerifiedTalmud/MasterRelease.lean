import VerifiedTalmud.Catalog

namespace Talmud.MasterRelease
open Catalog
set_option autoImplicit false

def release (p : Person) (a b : Prop) := p=«rav» ∧ (a ∨ b) ∨ p=«rabbi-yochanan-b-napacha» ∧ a

theorem contrast (a b : Prop) : (release «rav» a b ∧ ¬release «rabbi-yochanan-b-napacha» a b) ↔ b ∧ ¬a := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold release at *
  grind

theorem unanimity (a b : Prop) : (release «rav» a b ↔ release «rabbi-yochanan-b-napacha» a b) ↔ (b → a) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold release at *
  grind

end Talmud.MasterRelease
