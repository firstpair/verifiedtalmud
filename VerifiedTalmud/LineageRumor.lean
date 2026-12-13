import VerifiedTalmud.Catalog

namespace Talmud.LineageRumor
open Catalog
set_option autoImplicit false

def required (p : Person) (i r : Prop) := p=«rav» ∧ (i → r)

theorem absence (i r : Prop) (h : required «rav» i r) (x : ¬r) : ¬i ∧ required «rav» False r := by
  unfold required at *
  grind

theorem limit (r : Prop) : (required «rav» True r ∧ required «rav» False r) ↔ r := by
  unfold required at *
  grind

end Talmud.LineageRumor
