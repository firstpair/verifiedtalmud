import VerifiedTalmud.Catalog

namespace Talmud.DryMargin
open Catalog
set_option autoImplicit false

def length (p : Person) (u h : Nat) := p=«rabbi-yudan» ∧ (0<u ∧ 2*h=21*u)

theorem excess (u h : Nat) (x : length «rabbi-yudan» u h) : 10*u<h ∧ h<11*u ∧ 2*(h-10*u)=u := by
  unfold length at *
  grind

theorem shortening (u h k : Nat) (x : length «rabbi-yudan» u h) : (10*u≤h-k ↔ 2*k≤u) := by
  unfold length at *
  grind

end Talmud.DryMargin
