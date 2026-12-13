import VerifiedTalmud.Catalog

namespace Talmud.ArtisanMargin
open Catalog
set_option autoImplicit false

def safe (s r n e : Nat) := (n*s+e≤n*r)

theorem allowance (s k n e : Nat) : safe s (s+k) n e ↔ e≤n*k := by
  unfold safe
  rw [Nat.mul_add]
  omega

theorem order (s r n t e : Nat) (h : safe s r n e) (k : r≤t) : safe s t n e := by
  unfold safe at *
  exact Nat.le_trans h (Nat.mul_le_mul_left n k)

end Talmud.ArtisanMargin
