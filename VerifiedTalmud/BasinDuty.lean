import VerifiedTalmud.Catalog

namespace Talmud.BasinDuty
open Catalog
set_option autoImplicit false

def basin (p : Person) (d s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ d ∧ s ∨ p=«rav-chisda» ∧ d

theorem gap (d s : Prop) : (basin «rav-chisda» d s ∧ ¬basin «rabbi-yochanan-b-napacha» d s) ↔ d ∧ ¬s := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-chisda» := by decide
  unfold basin at *
  grind

theorem fit (d s : Prop) (h : basin «rabbi-yochanan-b-napacha» d s) : basin «rav-chisda» d s ∧ ¬basin «rabbi-yochanan-b-napacha» d (¬s) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-chisda» := by decide
  unfold basin at *
  grind

end Talmud.BasinDuty
