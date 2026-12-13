import VerifiedTalmud.Catalog

namespace Talmud.InitialPurityControls
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:11:4.
MODELING: Use Abun's report from Elazar on initially impure versus subsequently impure offerings. Restrict to the classification of liability in the stated case, where the current state is impure. -/

def origin (p : Person) (pureStart : Prop) (pureNow : Prop) (liable : Prop) := p=«rabbi-abun-jerusalem» ∧ (¬pureNow → (liable ↔ pureStart))

def current (pureNow : Prop) (liable : Prop) := liable ↔ pureNow

theorem sameEndpointCanConcealDifference (pureStart : Prop) (pureNow : Prop) (liable : Prop) : origin «rabbi-abun-jerusalem» pureStart pureNow liable → ¬pureNow → (¬current pureNow liable ↔ pureStart) := by
  unfold origin current at *
  grind

theorem historicalInference (pureStart : Prop) (pureNow : Prop) (liable : Prop) : origin «rabbi-abun-jerusalem» pureStart pureNow liable → ¬pureNow → (¬liable ↔ ¬pureStart) ∧ (liable → pureStart ∧ ¬pureNow) := by
  unfold origin at *
  grind

end Talmud.InitialPurityControls
