import VerifiedTalmud.Catalog

namespace Talmud.ReducedWater
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:6.
MODELING: Model repeated independent measures in quarter-log units. Do not infer an exact letter count from the analogy to shortened writing. -/

def allocation (p : Person) (vessels : Nat) (ordinary : Nat) (reduced : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ordinary=2*vessels ∧ reduced=vessels

theorem savingsIdentity (vessels : Nat) (ordinary : Nat) (reduced : Nat) : allocation «rabbi-yehudah-b-ilai» vessels ordinary reduced → ordinary-reduced=reduced := by
  unfold allocation at *
  grind

theorem supplyWindow (vessels : Nat) (ordinary : Nat) (reduced : Nat) : allocation «rabbi-yehudah-b-ilai» vessels ordinary reduced → vessels=2 → reduced≤2 ∧ 2<ordinary := by
  unfold allocation at *
  grind

end Talmud.ReducedWater
