import VerifiedTalmud.Catalog

namespace Talmud.DamagedFootwearMajority
open Catalog
set_option autoImplicit false

def passes (c n : Nat) := (c≤n ∧ n<c+c)

theorem complement (c n : Nat) (h : c≤n) : (passes c n ↔ n-c<c) ∧ (passes c n → ¬passes (n-c) n) := by
  unfold passes at *
  grind

theorem first (k : Nat) : passes (k+1) (k+k+1) ∧ ¬passes k (k+k) := by
  unfold passes at *
  grind

end Talmud.DamagedFootwearMajority
