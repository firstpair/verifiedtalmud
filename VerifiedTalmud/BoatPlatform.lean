import VerifiedTalmud.Catalog

namespace Talmud.BoatPlatform
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (w h : Nat) := p=«rav-huna» ∧ 0<w ∧ 0<h ∨ p=«rav-chisda» ∧ 4≤w ∧ 4≤h

theorem gap (w h : Nat) : (qualifies «rav-huna» w h ∧ ¬qualifies «rav-chisda» w h) ↔ 0<w ∧ 0<h ∧ (w<4 ∨ h<4) := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold qualifies at *
  grind

theorem enlarge (w h d : Nat) (x : qualifies «rav-huna» w h) : qualifies «rav-chisda» (w+d) (h+d) ↔ 4-w≤d ∧ 4-h≤d ∧ 4-w≤3 ∧ 4-h≤3 := by
  have y : «rav-huna» ≠ «rav-chisda» := by decide
  unfold qualifies at *
  grind

end Talmud.BoatPlatform
