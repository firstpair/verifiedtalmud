import VerifiedTalmud.Catalog

namespace Talmud.BaseShares
open Catalog
set_option autoImplicit false

def bases (p : Person) (r d q : Nat) := p=«rabbi-haggai» ∧ (r≤q ∧ q≤d)

theorem balance (r d q : Nat) (x : bases «rabbi-haggai» r d q) (h : r+d=2*q) : d-q=q-r ∧ (r=d ↔ r=q) := by
  unfold bases at *
  grind

theorem equal (r d q : Nat) (x : bases «rabbi-haggai» r d q) (h : d≤r) : r=q ∧ d=q := by
  unfold bases at *
  grind

end Talmud.BaseShares
