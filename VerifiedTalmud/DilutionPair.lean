import VerifiedTalmud.Catalog

namespace Talmud.DilutionPair
open Catalog
set_option autoImplicit false

def wine (p : Person) (d e l : Prop) := p=«rava» ∧ ((e ↔ d) ∧ (l ↔ d))

theorem paired (d e l : Prop) (x : wine «rava» d e l) : (e ↔ l) ∧ (¬e → ¬d) := by
  unfold wine at *
  grind

theorem identify (e l : Prop) : ¬(wine «rava» True e l ∧ wine «rava» False e l) ∧ (¬(e ↔ l) → ¬(wine «rava» True e l ∨ wine «rava» False e l)) := by
  unfold wine at *
  grind

end Talmud.DilutionPair
