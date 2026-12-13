import VerifiedTalmud.Catalog

namespace Talmud.GenerationAllocation
open Catalog

/- SOURCE: Sanhedrin 69b:10–11.
MODELING: Reconstruct the sugya’s numerical allocation, using its two-year deduction and seven-year remainder. The competing numbers test an inference about a sum, without asserting historical ages. -/

def ledger (p : Person) (elder : Nat) (middle : Nat) (last : Nat) := p=«achitofel» ∧ elder+middle+last+2+7=33

theorem forcedEquality (elder : Nat) (middle : Nat) (last : Nat) : ledger «achitofel» elder middle last → 8≤elder → 8≤middle → 8≤last → elder=8 ∧ middle=8 ∧ last=8 := by
  unfold ledger at *
  grind

theorem unequalAlternative (elder : Nat) (middle : Nat) (last : Nat) : ledger «achitofel» elder middle last → elder≥9 → middle≥9 → last≤6 ∧ ledger «achitofel» 9 9 6 := by
  unfold ledger at *
  grind

end Talmud.GenerationAllocation
