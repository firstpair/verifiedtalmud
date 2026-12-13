import VerifiedTalmud.Catalog

namespace Talmud.CoveredGrainCap
open Catalog

/- SOURCE: Bava Kamma 62a:4.
MODELING: Track the common barley assessment for the two reversed coverings reported by Mordekhai. Compare with compensating according to the underlying commodity, assuming wheat costs more. -/

def assessment (p : Person) (barley : Nat) (first : Nat) (second : Nat) := p=«rav-mordekhai» ∧ first=barley ∧ second=barley

theorem orderInvariance (barley : Nat) (wheat : Nat) (first : Nat) (second : Nat) : assessment «rav-mordekhai» barley first second → barley<wheat → first=second ∧ first<wheat ∧ second=barley := by
  unfold assessment at *
  grind

theorem combinedShortfall (barley : Nat) (wheat : Nat) (first : Nat) (second : Nat) : assessment «rav-mordekhai» barley first second → barley≤wheat → wheat+barley-(first+second)=wheat-barley := by
  unfold assessment at *
  grind

end Talmud.CoveredGrainCap
