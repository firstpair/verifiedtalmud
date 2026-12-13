import VerifiedTalmud.Catalog

namespace Talmud.AlternatePriests
open Catalog
set_option autoImplicit false

def available (p : Person) (n t : Nat) := p=«rava» ∧ t<n

theorem substitute (n t : Nat) (h : t≤n) : available «rava» n t ↔ n-t≥1 := by
  unfold available at *
  grind

theorem loss (n t k : Nat) (h : available «rava» n t) : available «rava» n (t+k) ↔ k<n-t := by
  unfold available at *
  grind

end Talmud.AlternatePriests
