import VerifiedTalmud.Catalog

namespace Talmud.DistinctJointWitnesses
open Catalog

/- SOURCE: Chullin 128b:13–14.
MODELING: Use disagreement on a joint and a kidney as two binary witnesses. Only the stated pairs are compared, without importing direction or presupposing transitivity of disagreement. -/

def joint (p : Person) (rebbiJoint : Prop) (akivaJoint : Prop) := p=rabi ∧ ¬(rebbiJoint ↔ akivaJoint)

def kidney (p : Person) (akivaKidney : Prop) (galileeKidney : Prop) := p=«rav-pappa» ∧ ¬(akivaKidney ↔ galileeKidney)

theorem conditionalComparison (rebbiJoint : Prop) (akivaJoint : Prop) (akivaKidney : Prop) (galileeKidney : Prop) : joint rabi rebbiJoint akivaJoint → kidney «rav-pappa» akivaKidney galileeKidney → ((rebbiJoint ↔ galileeKidney) ↔ (akivaJoint ↔ akivaKidney)) := by
  unfold joint kidney at *
  grind

theorem outerAgreementPossible (rebbiJoint : Prop) (akivaJoint : Prop) (akivaKidney : Prop) (galileeKidney : Prop) : joint rabi rebbiJoint akivaJoint → kidney «rav-pappa» akivaKidney galileeKidney → (akivaJoint ↔ akivaKidney) → (rebbiJoint ↔ galileeKidney) ∧ ¬(rebbiJoint ↔ akivaKidney) := by
  unfold joint kidney at *
  grind

end Talmud.DistinctJointWitnesses
