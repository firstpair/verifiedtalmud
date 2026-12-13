import VerifiedTalmud.Catalog

namespace Talmud.ClaimPeriod
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:14:2.
MODELING: Meir’s thirty-day limit concerns the unspecified case. Number days beginning at one and represent an immediate claim by day one. Exclude cases with independent timing evidence. -/

def withinTerm (p : Person) (day : Nat) := p=«rabbi-meir» ∧ (1≤day ∧ day≤30)

theorem criterion (day : Nat) : withinTerm «rabbi-meir» day ∧ day≠1 ↔ 2≤day ∧ day≤30 := by
  unfold withinTerm at *
  grind

theorem consequence (day : Nat) : withinTerm «rabbi-meir» day ∧ ¬withinTerm «rabbi-meir» (day+1) ↔ day=30 := by
  unfold withinTerm at *
  grind

end Talmud.ClaimPeriod
