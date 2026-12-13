import VerifiedTalmud.Catalog

namespace Talmud.ReinTransfer
open Catalog
set_option autoImplicit false

def delivery (p : Person) (f d : Prop) := p=«rav-huna» ∧ f ∧ d

theorem disjoint (f d : Prop) (h : delivery «rav-huna» f d) : ¬delivery «rav-huna» (¬f) d ∧ ¬delivery «rav-huna» f (¬d) := by
  unfold delivery at *
  grind

theorem noOwner (d : Prop) : ¬delivery «rav-huna» False d ∧ (delivery «rav-huna» True d ↔ d) := by
  unfold delivery at *
  grind

end Talmud.ReinTransfer
