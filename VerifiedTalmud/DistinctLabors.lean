import VerifiedTalmud.Catalog

namespace Talmud.DistinctLabors
open Catalog
set_option autoImplicit false

def offerings (p : Person) (n d o : Nat) := p=«rabbi-natan-habavli» ∧ (d≤n ∧ o=d)

theorem repetition (n d o k : Nat) (x : offerings «rabbi-natan-habavli» n d o) : offerings «rabbi-natan-habavli» (n+k) d o ∧ offerings «rabbi-natan-habavli» (n+k) (d+k) (o+k) := by
  unfold offerings at *
  grind

theorem excess (n d o : Nat) (x : offerings «rabbi-natan-habavli» n d o) : (o<n ↔ d<n) ∧ n-o=n-d := by
  unfold offerings at *
  grind

end Talmud.DistinctLabors
