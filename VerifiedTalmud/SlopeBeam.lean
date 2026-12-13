import VerifiedTalmud.Catalog

namespace Talmud.SlopeBeam
open Catalog
set_option autoImplicit false

def beam (p : Person) (d u : Nat) := p=«rabbi-meir» ∧ (0<u ∧ d≤4*u)

theorem band (d u : Nat) (h : 0<u) : (beam «rabbi-meir» d u ∧ ¬(d≤3*u)) ↔ 3*u<d ∧ d≤4*u := by
  unfold beam at *
  grind

theorem growth (d u k : Nat) (h : beam «rabbi-meir» d u) : (¬beam «rabbi-meir» (d+k) u ↔ 4*u-d<k) := by
  unfold beam at *
  grind

end Talmud.SlopeBeam
