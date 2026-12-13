import VerifiedTalmud.Catalog

namespace Talmud.RebuildingLod
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:1:8.
MODELING: Rabbi's ancient-wall tradition and the proposed later reconstruction by Elpaal. Track successive stages without assigning secular dates. Attested is the construction mentioned by the verse. -/

def sequence (p : Person) (walls : Nat) (ruin : Nat) (rebuilding : Nat) (attested : Nat) := p=rabi ∧ walls<ruin ∧ ruin<rebuilding ∧ attested=rebuilding

theorem notFirstConstruction (walls : Nat) (ruin : Nat) (rebuilding : Nat) (attested : Nat) : sequence rabi walls ruin rebuilding attested → walls+2≤attested ∧ attested≠walls := by
  unfold sequence at *
  grind

theorem earlierInterval (walls : Nat) (ruin : Nat) (rebuilding : Nat) (attested : Nat) : sequence rabi walls ruin rebuilding attested → attested-walls=(ruin-walls)+(rebuilding-ruin) := by
  unfold sequence at *
  grind

end Talmud.RebuildingLod
