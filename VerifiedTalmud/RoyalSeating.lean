import VerifiedTalmud.Catalog

namespace Talmud.RoyalSeating
open Catalog
set_option autoImplicit false

def seat (p : Person) (c r s : Prop) := p=«rav-chisda» ∧ ((c ∧ s → r))

theorem location (c r s : Prop) (x : seat «rav-chisda» c r s) (a : ¬r) : (s → ¬c) ∧ (c → ¬s) := by
  unfold seat at *
  grind

theorem exemption (r : Prop) : seat «rav-chisda» False r True ∧ (seat «rav-chisda» True r True ↔ r) := by
  unfold seat at *
  grind

end Talmud.RoyalSeating
