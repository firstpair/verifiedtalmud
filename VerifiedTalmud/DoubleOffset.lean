import VerifiedTalmud.Catalog

namespace Talmud.DoubleOffset
open Catalog

/- SOURCE: Eruvin 9a:5.
MODELING: Model Ashi’s combined horizontal and vertical offsets in full handbreadths. Compare the two separate strict limits with the stronger hypothetical test on their sum. -/

def joined (p : Person) (x y : Nat) := p=«rav-ashi» ∧ x<3 ∧ y<3

theorem maximum (a b : Nat) (h : joined «rav-ashi» a b) : a+b≤4 ∧ (a+b=4 ↔ a=2 ∧ b=2) := by
  unfold joined at *
  grind

theorem nonzero (a b : Nat) (h : joined «rav-ashi» a b) (k : a+b≥3) : 0<a ∧ 0<b := by
  unfold joined at *
  grind

end Talmud.DoubleOffset
