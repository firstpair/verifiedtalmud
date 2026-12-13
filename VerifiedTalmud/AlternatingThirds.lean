import VerifiedTalmud.Catalog

namespace Talmud.AlternatingThirds
open Catalog

/- SOURCE: Chullin 19a:19.
MODELING: Rav and Huna differ over three equal successive thirds of which only the middle fails the stated test. Analyze the proportions behind Rav’s positive example, without reconstructing Huna’s general rule. -/

def alternatingThirds (p : Person) (third : Nat) (valid : Nat) (total : Nat) := p=rav ∧ (0<third ∧ valid=2*third ∧ total=3*third)

theorem criterion (third : Nat) (valid : Nat) (total : Nat) (h : alternatingThirds rav third valid total) : total<2*valid := by
  unfold alternatingThirds at *
  grind

theorem consequence (third : Nat) (valid : Nat) (total : Nat) (h : alternatingThirds rav third valid total) : total-valid=2*valid-total := by
  unfold alternatingThirds at *
  grind

end Talmud.AlternatingThirds
