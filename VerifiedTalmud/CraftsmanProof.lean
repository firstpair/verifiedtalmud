import VerifiedTalmud.Catalog

namespace Talmud.CraftsmanProof
open Catalog
set_option autoImplicit false

def visible (p : Person) (b c : Prop) := p=«rav-zera» ∧ (b ∨ c)

theorem case (b c : Prop) : (visible «rav-zera» b c ∧ ¬visible «rav-zera» b False) ↔ c ∧ ¬b := by
  unfold visible at *
  grind

theorem unsettled (b : Prop) : ((visible «rav-zera» b True ↔ visible «rav-zera» b False) ↔ b) := by
  unfold visible at *
  grind

end Talmud.CraftsmanProof
