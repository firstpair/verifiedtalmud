import VerifiedTalmud.Catalog

namespace Talmud.AsymmetricMixture
open Catalog
set_option autoImplicit false

def nullified (p : Person) (c : Prop) := p=«rav-chisda» ∧ (¬c)

theorem difference (c r : Prop) : ¬(nullified «rav-chisda» c ↔ nullified «rav-chisda» r) ↔ ¬(c ↔ r) := by
  unfold nullified at *
  grind

theorem orientation (c r : Prop) (h : nullified «rav-chisda» c) (k : ¬nullified «rav-chisda» r) : r ∧ ¬c ∧ ¬(r → c) := by
  unfold nullified at *
  grind

end Talmud.AsymmetricMixture
