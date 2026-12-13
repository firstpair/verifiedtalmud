import VerifiedTalmud.Catalog

namespace Talmud.TwoCorners
open Catalog
set_option autoImplicit false

def corners (p : Person) (n a b : Nat) := p=«rebbi-simeon-from-mitzpeh» ∧ (a=n+n ∧ b=n+2*n)

theorem excess (n a b : Nat) (x : corners «rebbi-simeon-from-mitzpeh» n a b) : b-a=n ∧ 2*b=3*a := by
  unfold corners at *
  grind

theorem inference (n a b m : Nat) (x : corners «rebbi-simeon-from-mitzpeh» n a b) (y : a=2*m) : b=3*m ∧ (a=b ↔ m=0) := by
  unfold corners at *
  grind

end Talmud.TwoCorners
