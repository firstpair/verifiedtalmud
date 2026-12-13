import VerifiedTalmud.Catalog

namespace Talmud.DoubledMeasure
open Catalog

/- SOURCE: Sanhedrin 70a:5.
MODELING: Zeira’s proportional inference from doubling wine to doubling meat. Use common divisible units. The extrapolation between commodities is a premise. -/

def ratio (p : Person) (portion : Nat) (maneh : Nat) := p=«rav-zera» ∧ 2*portion=maneh

theorem uniqueRecovery (portion : Nat) (maneh : Nat) (other : Nat) : ratio «rav-zera» portion maneh → ratio «rav-zera» other maneh → portion=other := by
  unfold ratio at *
  grind

theorem halfBoundary (portion : Nat) (maneh : Nat) : ratio «rav-zera» portion maneh → 0<maneh → portion<maneh ∧ maneh-portion=portion := by
  unfold ratio at *
  grind

end Talmud.DoubledMeasure
