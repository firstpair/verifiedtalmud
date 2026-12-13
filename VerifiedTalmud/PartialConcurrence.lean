import VerifiedTalmud.Catalog

namespace Talmud.PartialConcurrence
open Catalog

/- SOURCE: Chullin 18b:2.
MODELING: Yosef separates two claims, finding agreement on one and disagreement on one. Count claims once, not once per authority. -/

def comparison (p : Person) (same : Nat) (differ : Nat) := p=«rav-yosef-b-chiyya» ∧ same+differ=2 ∧ same>0 ∧ differ>0

theorem uniqueDivision (same : Nat) (differ : Nat) : comparison «rav-yosef-b-chiyya» same differ → same=differ ∧ same=1 := by
  unfold comparison at *
  grind

theorem changedConclusion (same : Nat) (differ : Nat) : comparison «rav-yosef-b-chiyya» same differ → same+1=2 ∧ ¬comparison «rav-yosef-b-chiyya» (same+1) (differ-1) := by
  unfold comparison at *
  grind

end Talmud.PartialConcurrence
