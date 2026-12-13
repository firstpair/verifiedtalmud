import VerifiedTalmud.Catalog

namespace Talmud.PrincipalDistinction
open Catalog

/- SOURCE: Makkot 23b:4–6.
MODELING: Test Rav Ashi's distinction between principal assignment and any available human jurisdiction in the second case, against the first case taken as human. Leave the dispute over alternatives open. -/

def principalDiff (p : Person) (principalHuman : Prop) := p=«rav-ashi» ∧ ¬principalHuman

def anyDiff (principalHuman : Prop) (alternativeHuman : Prop) (alternativeExists : Prop) := ¬(principalHuman ∨ (alternativeExists ∧ alternativeHuman))

theorem disputedImplication (principalHuman : Prop) (alternativeHuman : Prop) (alternativeExists : Prop) : principalDiff «rav-ashi» principalHuman → (¬anyDiff principalHuman alternativeHuman alternativeExists ↔ alternativeExists ∧ alternativeHuman) := by
  unfold principalDiff anyDiff at *
  grind

theorem oneSidedDependence (principalHuman : Prop) (alternativeHuman : Prop) (alternativeExists : Prop) : anyDiff principalHuman alternativeHuman alternativeExists → principalDiff «rav-ashi» principalHuman ∧ (alternativeHuman → ¬alternativeExists) := by
  unfold principalDiff anyDiff at *
  grind

end Talmud.PrincipalDistinction
