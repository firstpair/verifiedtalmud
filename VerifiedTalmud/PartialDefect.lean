import VerifiedTalmud.Catalog

namespace Talmud.PartialDefect
open Catalog
set_option autoImplicit false

def portion (n i d : Nat) := (i+d=n ∧ 0<i ∧ 0<d)

theorem affected (n i d : Nat) (x : portion n i d) : i<n ∧ d=n-i ∧ 2≤n := by
  unfold portion at *
  grind

theorem one (n : Nat) : (portion n 1 (n-1) ↔ 2≤n) ∧ ¬portion n n 0 := by
  unfold portion at *
  grind

end Talmud.PartialDefect
