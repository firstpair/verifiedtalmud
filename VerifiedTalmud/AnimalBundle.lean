import VerifiedTalmud.Catalog

namespace Talmud.AnimalBundle
open Catalog
set_option autoImplicit false

def offspring (p : Person) (m a g : Prop) := p=«rav-chisda» ∧ (g ∧ (m ∨ a))

theorem joint (m g : Prop) : (offspring «rav-chisda» m True g ∧ ¬offspring «rav-chisda» m False g) ↔ g ∧ ¬m := by
  unfold offspring at *
  grind

theorem dependence (a g : Prop) : (offspring «rav-chisda» True a g ∧ ¬offspring «rav-chisda» False a g) ↔ g ∧ ¬a := by
  unfold offspring at *
  grind

end Talmud.AnimalBundle
