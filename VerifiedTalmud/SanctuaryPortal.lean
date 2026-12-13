import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryPortal
open Catalog
set_option autoImplicit false

def height (p : Person) (u : Prop) (h : Nat) := p=«rav» ∧ (h≤20 ∨ u ∧ h≤40)

theorem gap (h : Nat) : (height «rav» True h ∧ ¬ height «rav» False h) ↔ 20<h ∧ h≤40 := by
  unfold height at *
  grind

theorem scaling (h : Nat) : height «rav» True (2*h) ↔ height «rav» False h := by
  unfold height at *
  grind

end Talmud.SanctuaryPortal
