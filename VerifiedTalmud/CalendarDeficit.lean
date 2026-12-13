import VerifiedTalmud.Catalog

namespace Talmud.CalendarDeficit
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:3:8.
MODELING: Use day indices. Restrict the comparison to deficiency correction and exclude the separate end-of-year intercalation issue. -/

def compensate (p : Person) (base : Nat) (shortfall : Nat) (adjusted : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ adjusted=base+shortfall

def orderOnly (p : Person) (base : Nat) (adjusted : Nat) := p=rabi ∧ adjusted=base

theorem agreement (base : Nat) (shortfall : Nat) (adjusted : Nat) : compensate «rabban-shimon-b-gamliel-(ii)» base shortfall adjusted ∧ orderOnly rabi base adjusted ↔ shortfall=0 ∧ adjusted=base := by
  unfold compensate orderOnly at *
  grind

theorem comparisonBound (base : Nat) (shortfall : Nat) (adjusted : Nat) : compensate «rabban-shimon-b-gamliel-(ii)» base shortfall adjusted → (base+1<adjusted ↔ 2≤shortfall) := by
  unfold compensate at *
  grind

end Talmud.CalendarDeficit
