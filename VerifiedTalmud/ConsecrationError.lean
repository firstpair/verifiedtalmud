import VerifiedTalmud.Catalog

namespace Talmud.ConsecrationError
open Catalog
set_option autoImplicit false

def special (n : Nat) := (n=9 ∨ n=10 ∨ n=11)

theorem interval (n : Nat) : special n ↔ n≤11 ∧ 10≤n+1 := by
  unfold special at *
  grind

theorem boundary (n : Nat) (h : special n) : (special (n-1) ∧ special (n+1)) ↔ n=10 := by
  unfold special at *
  grind

end Talmud.ConsecrationError
