import VerifiedTalmud.Catalog

namespace Talmud.WineStage
open Catalog
set_option autoImplicit false

def fixed (p : Person) (d t k : Nat) := p=«rabbi-akiva» ∧ d≤k ∧ k≤t

theorem between (d t k : Nat) (a : d≤k) : d≤t ∧ ¬fixed «rabbi-akiva» d t k ↔ d≤t ∧ t<k := by
  unfold fixed at *
  grind

theorem advance (d t k u : Nat) (a : fixed «rabbi-akiva» d t k) : fixed «rabbi-akiva» d (t+u) k ∧ (fixed «rabbi-akiva» d t (k+u) ↔ u≤t-k) := by
  unfold fixed at *
  grind

end Talmud.WineStage
