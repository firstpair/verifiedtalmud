import VerifiedTalmud.Catalog

namespace Talmud.OilBrackets
open Catalog
set_option autoImplicit false

def bracket (l u h : Nat) := (l<h ∧ h≤u)

theorem unique (l u h k : Nat) (a : bracket l u h) (b : bracket l u k) (x : u=l+1) : h=k ∧ h=u := by
  unfold bracket at *
  grind

theorem seven (l u h : Nat) (a : bracket l u h) : 7*l<7*h ∧ 7*h≤7*u ∧ (u=h → 7*u=7*h) := by
  unfold bracket at *
  grind

end Talmud.OilBrackets
