import VerifiedTalmud.Catalog

namespace Talmud.LampNearness
open Catalog
set_option autoImplicit false

def practice (p : Person) (n r : Prop) := p=«rav-zera» ∧ ((r → n))

theorem limit (r : Prop) : (practice «rav-zera» True r ∧ ¬practice «rav-zera» False r) ↔ r := by
  unfold practice at *
  grind

theorem observation (n : Prop) : (practice «rav-zera» n True ∧ practice «rav-zera» n False) ↔ n := by
  unfold practice at *
  grind

end Talmud.LampNearness
