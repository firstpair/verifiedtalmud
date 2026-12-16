import VerifiedTalmud.CatalogAdditions

namespace Talmud.AhimanRanking
open Catalog

/- SOURCE: Sotah 34b:9.
MODELING: Test the superlative about Ahiman in the named trio on a strict numerical skill ranking. Do not read physical effects as skill comparisons. -/

def foremost (p brother1 brother2 : Person) (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) := p=«ahiman» ∧ brother1=«sheshai-son-of-anak» ∧ brother2=«talmai-son-of-anak» ∧ sheshai<ahimanValue ∧ talmai<ahimanValue

theorem combinedBound (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) : foremost «ahiman» «sheshai-son-of-anak» «talmai-son-of-anak» ahimanValue sheshai talmai → sheshai+talmai+2≤2*ahimanValue := by
  unfold foremost at *
  grind

theorem underdetermination (ahimanValue : Nat) (sheshai : Nat) (talmai : Nat) : foremost «ahiman» «sheshai-son-of-anak» «talmai-son-of-anak» ahimanValue sheshai talmai ↔ foremost «ahiman» «sheshai-son-of-anak» «talmai-son-of-anak» ahimanValue talmai sheshai := by
  unfold foremost at *
  grind

end Talmud.AhimanRanking
