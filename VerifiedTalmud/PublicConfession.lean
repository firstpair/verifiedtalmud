import VerifiedTalmud.Catalog

namespace Talmud.PublicConfession
open Catalog
set_option autoImplicit false

def reveal (p : Person) (f h : Prop) := p=«rav» ∧ f ∨ p=«rav-nachman-b-yaakov» ∧ h

theorem opposite (f h : Prop) : (reveal «rav» f h ∧ ¬reveal «rav-nachman-b-yaakov» f h) ↔ f ∧ ¬h := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold reveal at *
  grind

theorem common (f h : Prop) : (reveal «rav» f h ↔ reveal «rav-nachman-b-yaakov» f h) ↔ (f ↔ h) := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold reveal at *
  grind

end Talmud.PublicConfession
