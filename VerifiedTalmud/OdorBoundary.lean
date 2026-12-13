import VerifiedTalmud.Catalog

namespace Talmud.OdorBoundary
open Catalog
set_option autoImplicit false

def distance (p : Person) (e d : Nat) := p=«rabbi-ammi» ∧ (e+4≤d)

theorem miss (e d : Nat) (h : 4≤d) : (¬distance «rabbi-ammi» e d ↔ d-4<e) ∧ (e>0 → ¬distance «rabbi-ammi» e 4) := by
  unfold distance at *
  grind

theorem change (e d k : Nat) (x : distance «rabbi-ammi» e d) : (distance «rabbi-ammi» (e+k) d ↔ k≤d-(e+4)) ∧ distance «rabbi-ammi» (e+k) (d+k) := by
  unfold distance at *
  grind

end Talmud.OdorBoundary
