import VerifiedTalmud.Catalog

namespace Talmud.SeatReturn
open Catalog
set_option autoImplicit false

def contrast (p : Person) (m a r : Prop) := p=«rav-pappa» ∧ ((a ↔ m) ∧ r)

theorem extension (m a r : Prop) (h : contrast «rav-pappa» m a r) : (r ∧ ¬a) ↔ ¬m := by
  unfold contrast at *
  grind

theorem lostInference (m a r : Prop) (h : contrast «rav-pappa» m a r) : (a → m) ∧ ((r → m) ↔ a) := by
  unfold contrast at *
  grind

end Talmud.SeatReturn
