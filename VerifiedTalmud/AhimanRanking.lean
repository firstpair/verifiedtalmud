import VerifiedTalmud.Catalog

namespace Talmud.AhimanRanking
open Catalog

/- SOURCE: Sotah 34b:9.
MODELING: Test the superlative about Ahiman in the named trio on a strict numerical skill ranking. Do not read physical effects as skill comparisons. -/

def foremost (p : Person) (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) := p=«ahiman» ∧ sheshai<ahimanValue ∧ talmai<ahimanValue

theorem combinedBound (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) : foremost «ahiman» ahimanValue sheshai talmai → sheshai+talmai+2≤2*ahimanValue := by
  unfold foremost at *
  grind

theorem underdetermination (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) : foremost «ahiman» ahimanValue sheshai talmai ↔ foremost «ahiman» ahimanValue talmai sheshai := by
  unfold foremost at *
  grind

end Talmud.AhimanRanking
