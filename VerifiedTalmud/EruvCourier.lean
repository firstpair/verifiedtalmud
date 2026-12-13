import VerifiedTalmud.Catalog

namespace Talmud.EruvCourier
open Catalog
set_option autoImplicit false

def admitted (p : Person) (c r : Prop) := p=«rav-huna» ∧ (c ∨ r)

theorem courier (c : Prop) : admitted «rav-huna» c True ∧ ¬admitted «rav-huna» c False ↔ ¬c := by
  unfold admitted at *
  grind

theorem unsupported (r : Prop) : (admitted «rav-huna» True r ↔ admitted «rav-huna» False r) ↔ r := by
  unfold admitted at *
  grind

end Talmud.EruvCourier
