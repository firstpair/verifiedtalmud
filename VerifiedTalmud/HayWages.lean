import VerifiedTalmud.Catalog

namespace Talmud.HayWages
open Catalog
set_option autoImplicit false

def accept (p : Person) (l w : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬l ∧ w

theorem distinguish (w : Prop) : accept «rav-nachman-b-yaakov» False w ∧ ¬accept «rav-nachman-b-yaakov» True w ↔ w := by
  unfold accept at *
  grind

theorem difference (l w : Prop) (x : ¬accept «rav-nachman-b-yaakov» l w) : accept «rav-nachman-b-yaakov» False w ↔ w ∧ l := by
  unfold accept at *
  grind

end Talmud.HayWages
