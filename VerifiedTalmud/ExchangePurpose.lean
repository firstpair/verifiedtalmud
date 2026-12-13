import VerifiedTalmud.Catalog

namespace Talmud.ExchangePurpose
open Catalog
set_option autoImplicit false

def both (p : Person) (a b x y : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((x ↔ a) ∧ (y ↔ b))

theorem mixed (a b x y : Prop) (h : both «rabbi-yehudah-b-ilai» a b x y) : (x ↔ ¬y) ↔ (a ↔ ¬b) := by
  unfold both at *
  grind

theorem uniform (a b : Prop) : both «rabbi-yehudah-b-ilai» a b True True ↔ a ∧ b := by
  unfold both at *
  grind

end Talmud.ExchangePurpose
