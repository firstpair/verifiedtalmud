import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousValues
open Catalog

/- SOURCE: Arakhin 8a:2.
MODELING: Rav Adda bar Ahava’s question remains open. No choice between the homonymous catalog entries. Work in half-sela units, contrasting equal division with each obligation reaching all the funds. -/

def divide (fund x y : Nat) := x+y=fund ∧ x=y
def both (fund x y : Nat) := x=fund ∧ y=fund

theorem splitFive (x y : Nat) (h : divide 10 x y) : x=5 ∧ y=5 := by
  unfold divide at *; omega

theorem gap (f x y : Nat) (h : both f x y) : x+y-f=f := by
  unfold both at *; omega

theorem different (f x y : Nat) (h : 0<f) : ¬(divide f x y ∧ both f x y) := by
  unfold divide both at *
  grind

end Talmud.SimultaneousValues
