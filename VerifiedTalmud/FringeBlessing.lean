import VerifiedTalmud.Catalog

namespace Talmud.FringeBlessing
open Catalog
set_option autoImplicit false

def criterion (p : Person) (v b : Prop) := p=«rav-chisda» ∧ ((v → ¬b) ∧ (¬v → b))

theorem conflict (v b : Prop) (h : criterion «rav-chisda» v b) (k : ¬v) : b ∧ ¬criterion «rav-chisda» v False := by
  unfold criterion at *
  grind

theorem diagnosis (v b : Prop) : ¬criterion «rav-chisda» v b ↔ (v ↔ b) := by
  unfold criterion at *
  grind

end Talmud.FringeBlessing
