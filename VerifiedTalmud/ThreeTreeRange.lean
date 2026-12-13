import VerifiedTalmud.Catalog

namespace Talmud.ThreeTreeRange
open Catalog
set_option autoImplicit false

def spacing (p : Person) (d : Nat) := p=«rava» ∧ (4≤d ∧ d≤16)

theorem buffer (d k : Nat) (h : spacing «rava» d) : (spacing «rava» (d-k) ∧ spacing «rava» (d+k)) ↔ k≤d-4 ∧ k≤16-d := by
  unfold spacing at *
  grind

theorem center (d : Nat) : (spacing «rava» (d-6) ∧ spacing «rava» (d+6)) ↔ d=10 := by
  unfold spacing at *
  grind

end Talmud.ThreeTreeRange
