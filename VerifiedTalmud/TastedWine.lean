import VerifiedTalmud.Catalog

namespace Talmud.TastedWine
open Catalog
set_option autoImplicit false

def permit (p : Person) (t : Prop) := t ∧ p=«rav-huna» ∨ ¬t ∧ (p=«rav-assi» ∨ p=«rav-huna»)

theorem gap (t : Prop) : permit «rav-huna» t ∧ ¬permit «rav-assi» t ↔ t := by
  have d : «rav-assi» ≠ «rav-huna» := by decide
  unfold permit at *
  grind

theorem identify (p : Person) (t : Prop) (h : permit p t) (a : t) : p=«rav-huna» ∧ permit p False ∧ ¬permit «rav-assi» t := by
  have d : «rav-assi» ≠ «rav-huna» := by decide
  unfold permit at *
  grind

end Talmud.TastedWine
