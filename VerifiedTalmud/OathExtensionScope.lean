import VerifiedTalmud.Catalog

namespace Talmud.OathExtensionScope
open Catalog
set_option autoImplicit false

def mentions (p : Person) (i j r : Prop) := p=«rabbi-akiva» ∧ ((i ∨ j) ∧ (j ∨ r))

theorem narrow (i j r : Prop) (x : mentions «rabbi-akiva» i j r) (y : ¬i ∨ ¬r) : j := by
  unfold mentions at *
  grind

theorem joint (i j r : Prop) : (mentions «rabbi-akiva» i j r ∧ ¬j) ↔ i ∧ r ∧ ¬j := by
  unfold mentions at *
  grind

end Talmud.OathExtensionScope
