import VerifiedTalmud.Catalog

namespace Talmud.PossessionPriority
open Catalog
set_option autoImplicit false

def payment (p : Person) (d h : Prop) := p=«rav-huna» ∧ (d ∨ h) ∨ p=«rabbi-yochanan-b-napacha» ∧ h

theorem distinguish (d h : Prop) : (payment «rav-huna» d h ∧ ¬payment «rabbi-yochanan-b-napacha» d h) ↔ d ∧ ¬h := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold payment at *
  grind

theorem no_demand (h : Prop) : (payment «rav-huna» False h ↔ payment «rabbi-yochanan-b-napacha» False h) ∧ (payment «rabbi-yochanan-b-napacha» False h ↔ h) := by
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold payment at *
  grind

end Talmud.PossessionPriority
