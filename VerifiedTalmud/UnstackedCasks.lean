import VerifiedTalmud.Catalog

namespace Talmud.UnstackedCasks
open Catalog
set_option autoImplicit false

def layout (s n c d : Nat) := (n=s+2*d ∧ s+d≤c)

theorem need (s n c d : Nat) (h : layout s n c d) (k : c<n) : n-c≤d ∧ 0<d := by
  unfold layout at *
  grind

theorem separate (s n c d : Nat) (h : layout s n c d) : (layout n n c 0 ↔ d≤c-(s+d)) := by
  unfold layout at *
  grind

end Talmud.UnstackedCasks
