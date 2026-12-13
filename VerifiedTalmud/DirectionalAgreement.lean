import VerifiedTalmud.Catalog

namespace Talmud.DirectionalAgreement
open Catalog
set_option autoImplicit false

def asymmetric (p : Person) (s j : Prop) := p=«rav-zera» ∧ (s ∧ ¬j)

theorem directed (s j : Prop) (x : asymmetric «rav-zera» s j) : ¬(s → j) ∧ ¬(s ↔ j) ∧ (j → s) := by
  unfold asymmetric at *
  grind

theorem limits (s j : Prop) (x : asymmetric «rav-zera» s j) : ¬(¬s ∧ ¬j) ∧ ¬(s ∧ j) ∧ ¬asymmetric «rav-zera» j s := by
  unfold asymmetric at *
  grind

end Talmud.DirectionalAgreement
