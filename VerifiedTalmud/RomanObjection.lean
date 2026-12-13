import VerifiedTalmud.Catalog

namespace Talmud.RomanObjection
open Catalog
set_option autoImplicit false

def direction (d a b : Nat) := (a=0 ∧ b=d)

theorem symmetry (d a b : Nat) (h : direction d a b) : (a=b ↔ d=0) ∧ a+b=d := by
  unfold direction at *
  grind

theorem uniform (d a b : Nat) (h : direction d a b) (x : 0<d) : ¬∃ n : Nat, n=a ∧ n=b := by
  unfold direction at *
  grind

end Talmud.RomanObjection
