import VerifiedTalmud.Catalog

namespace Talmud.CrownNullification
open Catalog
set_option autoImplicit false

def crown (p : Person) (r b u : Prop) := p=«rav-nachman-b-yaakov» ∧ ((¬r → b) ∧ (b → ¬u))

theorem necessary (r b u : Prop) (x : crown «rav-nachman-b-yaakov» r b u) : (u → r ∧ ¬b) ∧ (¬r → ¬u) := by
  unfold crown at *
  grind

theorem limits (u : Prop) : crown «rav-nachman-b-yaakov» True False u ∧ (crown «rav-nachman-b-yaakov» False True u ↔ ¬u) := by
  unfold crown at *
  grind

end Talmud.CrownNullification
