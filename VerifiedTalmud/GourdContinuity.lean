import VerifiedTalmud.Catalog

namespace Talmud.GourdContinuity
open Catalog
set_option autoImplicit false

def positions (p : Person) (e r c : Prop) := p=«rav-pappa» ∧ (r ∧ (c ↔ e))

theorem dispute (e r c : Prop) (h : positions «rav-pappa» e r c) : (r ∧ ¬c) ↔ ¬e := by
  unfold positions at *
  grind

theorem order (e r c : Prop) (h : positions «rav-pappa» e r c) : (c → r) ∧ ((r ↔ c) ↔ e) := by
  unfold positions at *
  grind

end Talmud.GourdContinuity
