import VerifiedTalmud.Catalog

namespace Talmud.PloughDepth
open Catalog
set_option autoImplicit false

def buried (d : Nat) := (3<d)

theorem margin (d : Nat) (x : buried d) : 4≤d ∧ (d-3=1 ↔ d=4) := by
  unfold buried at *
  grind

theorem disturbance (d k : Nat) (x : buried d) : (buried (d-k) ↔ k<d-3) := by
  unfold buried at *
  grind

end Talmud.PloughDepth
