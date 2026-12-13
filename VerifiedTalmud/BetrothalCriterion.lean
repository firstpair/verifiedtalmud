import VerifiedTalmud.Catalog

namespace Talmud.BetrothalCriterion
open Catalog

/- SOURCE: Temurah 29b:22–23.
MODELING: Abaye's proposed reconciliation uses Akiva's exclusion of betrothal in prohibited cases and a second step from ineffective betrothal to the payment restriction. These are one-way premises. -/

def gate (p : Person) (prohibited : Prop) (effective : Prop) := p=Person.akiva ∧ (prohibited → ¬effective)

def bridge (p : Person) (effective : Prop) (paymentBar : Prop) := p=abaye ∧ (¬effective → paymentBar)

theorem twoStepCoverage (prohibited : Prop) (effective : Prop) (paymentBar : Prop) : gate Person.akiva prohibited effective → bridge abaye effective paymentBar → prohibited → paymentBar := by
  unfold gate bridge at *
  grind

theorem limitOfConverse  : gate Person.akiva False True ∧ bridge abaye True True := by
  unfold gate bridge at *
  grind

end Talmud.BetrothalCriterion
