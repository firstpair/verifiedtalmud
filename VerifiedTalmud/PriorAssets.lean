import VerifiedTalmud.Catalog

namespace Talmud.PriorAssets
open Catalog
set_option autoImplicit false

def valid (p : Person) (i m s : Nat) := p=«rabban-gamliel» ∧ i<m ∧ m≤s

theorem window (i m s : Nat) (h : valid «rabban-gamliel» i m s) : i<s ∧ m-i≤s-i := by
  unfold valid at *
  grind

theorem shift (i m s k : Nat) (h : valid «rabban-gamliel» i m s) : valid «rabban-gamliel» (i+k) m s ↔ k<m-i := by
  unfold valid at *
  grind

end Talmud.PriorAssets
