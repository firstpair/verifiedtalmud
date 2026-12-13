import VerifiedTalmud.Catalog

namespace Talmud.MourningBoundary
open Catalog
set_option autoImplicit false

def ready (p : Person) (d : Nat) := p=«rabbi-ammi» ∧ (30≤d)

theorem interval (d : Nat) : (ready «rabbi-ammi» d ∧ d<31) ↔ d=30 := by
  unfold ready at *
  grind

theorem anticipation (d : Nat) (x : ready «rabbi-ammi» d) : ¬ready «rabbi-ammi» (d-1) ↔ d=30 := by
  unfold ready at *
  grind

end Talmud.MourningBoundary
