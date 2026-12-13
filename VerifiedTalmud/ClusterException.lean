import VerifiedTalmud.Catalog

namespace Talmud.ClusterException
open Catalog
set_option autoImplicit false

def cluster (p : Person) (f n : Nat) := p=«rabbi-chiyya» ∧ (f=2*n ∨ f=n)

theorem larger (f n : Nat) (x : cluster «rabbi-chiyya» f n) (y : 2<n) : 2<f ∧ f≤2*n := by
  unfold cluster at *
  grind

theorem reverse (f n : Nat) (h : cluster «rabbi-chiyya» f n) (k : f≤2) : n≤2 ∧ (n=2 → f=n) := by
  unfold cluster at *
  grind

end Talmud.ClusterException
