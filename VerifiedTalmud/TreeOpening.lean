import VerifiedTalmud.Catalog

namespace Talmud.TreeOpening
open Catalog
set_option autoImplicit false

def opening (p : Person) (w : Nat) := p=«rabbi-yohanan-b-nuri» ∧ (w≤10)

theorem crossing (w k : Nat) (h : opening «rabbi-yohanan-b-nuri» w) : ¬ opening «rabbi-yohanan-b-nuri» (w+k) ↔ 10-w<k := by
  unfold opening at *
  grind

theorem symmetric (w k : Nat) (h : opening «rabbi-yohanan-b-nuri» (w+2*k)) : opening «rabbi-yohanan-b-nuri» (w+k) ∧ k≤5 := by
  unfold opening at *
  grind

end Talmud.TreeOpening
