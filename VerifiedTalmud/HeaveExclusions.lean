import VerifiedTalmud.Catalog

namespace Talmud.HeaveExclusions
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:1:2.
MODELING: Reconstruct Samuel bar Nahman’s four textual exclusions. The third covers two listed categories. Passing these tests does not decide other conditions. -/

def earlier (foreign : Prop) (minor : Prop) (deaf : Prop) (impaired : Prop) := foreign ∨ minor ∨ deaf ∨ impaired

def allBars (p : Person) (foreign : Prop) (minor : Prop) (deaf : Prop) (impaired : Prop) (other : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (foreign ∨ minor ∨ (deaf ∨ impaired) ∨ other)

theorem ownershipAlone (foreign : Prop) (minor : Prop) (deaf : Prop) (impaired : Prop) (other : Prop) : allBars «rabbi-shmuel-b-nahmani» foreign minor deaf impaired other ∧ ¬earlier foreign minor deaf impaired ↔ other ∧ ¬foreign ∧ ¬minor ∧ ¬deaf ∧ ¬impaired := by
  unfold earlier allBars at *
  grind

theorem sharedClause (foreign : Prop) (minor : Prop) (deaf : Prop) (impaired : Prop) (other : Prop) : ¬foreign → ¬minor → ¬other → (allBars «rabbi-shmuel-b-nahmani» foreign minor deaf impaired other ↔ allBars «rabbi-shmuel-b-nahmani» False False impaired deaf False) := by
  unfold allBars at *
  grind

end Talmud.HeaveExclusions
