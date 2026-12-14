import VerifiedTalmud.Catalog

namespace Talmud.LodWitnessRisk
open Catalog
set_option autoImplicit false

def loss (p : Person) (n d r : Nat) := p=«rabban-gamliel» ∧ (40<n ∧ d≤n ∧ r+d=n)

theorem future (n d r : Nat) (x : loss «rabban-gamliel» n d r) : (r=0 ↔ d=n) ∧ (d≤40 → 0<r) := by
  unfold loss at *
  grind

theorem threshold (n d r k : Nat) (x : loss «rabban-gamliel» n d r) : (r<k ↔ n<d+k) ∧ (k≤r → d≤n-k) := by
  unfold loss at *
  grind

end Talmud.LodWitnessRisk
