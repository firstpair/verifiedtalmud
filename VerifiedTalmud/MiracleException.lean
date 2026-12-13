import VerifiedTalmud.Catalog

namespace Talmud.MiracleException
open Catalog

/- SOURCE: Pesachim 112a:7.
MODELING: For the two stated cases, model Akiva’s counsel to avoid reliance in ordinary need, with publicity of the miracle removing that counsel. Removing it does not compel a donation. -/

def counsel (p : Person) (need : Prop) (publicity : Prop) (avoidHelp : Prop) := p=Person.akiva ∧ (avoidHelp ↔ need ∧ ¬publicity)

theorem explainingSilence (need : Prop) (publicity : Prop) (avoidHelp : Prop) : counsel Person.akiva need publicity avoidHelp → need → (¬avoidHelp ↔ publicity) := by
  unfold counsel at *
  grind

theorem policyShift (need : Prop) (avoidHelp : Prop) : (counsel Person.akiva need False avoidHelp ↔ counsel Person.akiva need True avoidHelp) ↔ ¬need := by
  unfold counsel at *
  grind

end Talmud.MiracleException
