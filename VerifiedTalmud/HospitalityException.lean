import VerifiedTalmud.Catalog

namespace Talmud.HospitalityException
open Catalog

/- SOURCE: Taanit 20b:14–15.
MODELING: Rava identifies the meal invitation as the exception to practices he can follow. Restrict to individual practices, with other standing for a distinct reported custom. No reasons for inability are assumed. -/

def assessment (p : Person) (other : Prop) (invitation : Prop) (canFollow : Prop) := p=rava ∧ (other → canFollow) ∧ (invitation → ¬canFollow)

def separate (other : Prop) (invitation : Prop) := other ∨ invitation

theorem identificationByFeasibility (other : Prop) (invitation : Prop) (canFollow : Prop) : assessment rava other invitation canFollow → separate other invitation → (¬canFollow ↔ invitation ∧ ¬other) := by
  unfold assessment separate at *
  grind

theorem whyIndividualScopeMatters (other : Prop) (invitation : Prop) : other → invitation → ¬assessment rava other invitation True ∧ ¬assessment rava other invitation False := by
  unfold assessment at *
  grind

end Talmud.HospitalityException
