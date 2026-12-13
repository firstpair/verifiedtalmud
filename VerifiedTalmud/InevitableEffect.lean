import VerifiedTalmud.Catalog

namespace Talmud.InevitableEffect
open Catalog
set_option autoImplicit false

def intent (p : Person) (i g e : Prop) := p=«rava» ∧ ((e ↔ i ∨ g))

theorem application (g : Prop) : (intent «rava» False g True ∧ intent «rava» True g True) ↔ g := by
  unfold intent at *
  grind

theorem vary (i e : Prop) : (intent «rava» i False e ∧ intent «rava» i True e) ↔ i ∧ e := by
  unfold intent at *
  grind

end Talmud.InevitableEffect
