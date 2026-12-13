import VerifiedTalmud.Catalog

namespace Talmud.RockDividedRoots
open Catalog

/- SOURCE: Bava Batra 27b:3–8.
MODELING: Under the final rock-divider answer, encode only whether fruit on each side contains any liable component. Rabbi's mixing above the divide spreads either duty to both sides. Rabban Shimon ben Gamliel keeps each side separate. No quantities or tithe rates inferred. -/

def mixed (p : Person) (leftDuty : Prop) (rightDuty : Prop) (leftFruit : Prop) (rightFruit : Prop) := p=rabi ∧ (leftFruit ↔ leftDuty ∨ rightDuty) ∧ (rightFruit ↔ leftDuty ∨ rightDuty)

def separate (p : Person) (leftDuty : Prop) (rightDuty : Prop) (leftFruit : Prop) (rightFruit : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (leftFruit ↔ leftDuty) ∧ (rightFruit ↔ rightDuty)

theorem agreementCriterion (leftDuty : Prop) (rightDuty : Prop) (leftFruit : Prop) (rightFruit : Prop) : separate «rabban-shimon-b-gamliel-(ii)» leftDuty rightDuty leftFruit rightFruit → (mixed rabi leftDuty rightDuty leftFruit rightFruit ↔ (leftDuty ↔ rightDuty)) := by
  unfold mixed separate at *
  grind

theorem oneChangedSide (leftDuty : Prop) (rightDuty : Prop) (leftFruit : Prop) (rightFruit : Prop) : leftDuty → ¬rightDuty → (mixed rabi leftDuty rightDuty leftFruit rightFruit ∨ separate «rabban-shimon-b-gamliel-(ii)» leftDuty rightDuty leftFruit rightFruit) → leftFruit ∧ (mixed rabi leftDuty rightDuty leftFruit rightFruit ↔ rightFruit) ∧ (separate «rabban-shimon-b-gamliel-(ii)» leftDuty rightDuty leftFruit rightFruit ↔ ¬rightFruit) := by
  unfold mixed separate at *
  grind

end Talmud.RockDividedRoots
