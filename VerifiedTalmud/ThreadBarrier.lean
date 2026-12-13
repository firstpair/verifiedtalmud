import VerifiedTalmud.Catalog

namespace Talmud.ThreadBarrier
open Catalog
set_option autoImplicit false

def interpose (p : Person) (v : Prop) (w h : Nat) := p=«rav-chisda» ∧ 0<w ∧ 0<h ∧ (v ∨ 3≤w ∧ 3≤h)

theorem distinguish (w h : Nat) : interpose «rav-chisda» True w h ∧ ¬interpose «rav-chisda» False w h ↔ 0<w ∧ 0<h ∧ (w<3 ∨ h<3) := by
  unfold interpose at *
  grind

theorem grow (w h k : Nat) : interpose «rav-chisda» False (w+k) (h+k) ↔ 3-w≤k ∧ 3-h≤k := by
  unfold interpose at *
  grind

end Talmud.ThreadBarrier
