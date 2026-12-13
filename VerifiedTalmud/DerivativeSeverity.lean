import VerifiedTalmud.Catalog

namespace Talmud.DerivativeSeverity
open Catalog

/- SOURCE: Zevachim 48b:25–27.
MODELING: Preserve alternative attribution to Rabba bar Sheila. Contrast the proposed prohibition of greater derivative severity with the special-feature rebuttal. -/

def inference (p : Person) (primary : Prop) (secondary : Prop) := p=«rabba-bar-sheila» ∧ (secondary → primary)

def objection (primary : Prop) (secondary : Prop) (special : Prop) := secondary ∧ ¬special → primary

theorem distinguishingFeature (primary : Prop) (secondary : Prop) (special : Prop) : objection primary secondary special ∧ ¬inference «rabba-bar-sheila» primary secondary ↔ secondary ∧ ¬primary ∧ special := by
  unfold inference objection at *
  grind

theorem contrapositive (primary : Prop) (secondary : Prop) (special : Prop) : objection primary secondary special → ¬primary → ¬special → ¬secondary := by
  unfold objection at *
  grind

end Talmud.DerivativeSeverity
