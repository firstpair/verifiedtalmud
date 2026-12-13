import VerifiedTalmud.Catalog

namespace Talmud.WeighedPurchase
open Catalog
set_option autoImplicit false

def claim (p : Person) (e b : Prop) := p=«rav» ∧ (¬b ∨ e)

theorem addition (b : Prop) : (claim «rav» True b ∧ ¬ claim «rav» False b) ↔ b := by
  unfold claim at *
  grind

theorem seller (e : Prop) : (claim «rav» e True ↔ claim «rav» e False) ↔ e := by
  unfold claim at *
  grind

end Talmud.WeighedPurchase
