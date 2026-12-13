import VerifiedTalmud.Catalog

namespace Talmud.SinglePepper
open Catalog
set_option autoImplicit false

def pepper (p : Person) (n : Nat) := p=«rabbi-meir» ∧ ((n=1 ∨ n=2 ∨ n=3) ∧ n≠1)

theorem impossible (n : Nat) (h : pepper «rabbi-meir» n) : 1<n ∧ n≤3 ∧ ¬(n=1) := by
  unfold pepper at *
  grind

theorem adding (n k : Nat) (h : pepper «rabbi-meir» n) (x : 0<k) (y : pepper «rabbi-meir» (n+k)) : n=2 ∧ k=1 := by
  unfold pepper at *
  grind

end Talmud.SinglePepper
