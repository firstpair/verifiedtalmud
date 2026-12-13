import VerifiedTalmud.Catalog

namespace Talmud.JugsOrJugfuls
open Catalog

/- SOURCE: Ketubot 108b:7–9.
MODELING: Rava distinguishes a claim measured by jugfuls of oil from a claim including the vessels. Compare an admission of precisely one item with the dual-claim situation reported from Shmuel. -/

def overlap (p : Person) (fullJugs : Prop) (oilAdmitted : Prop) (jugsAdmitted : Prop) := p=rava ∧ (oilAdmitted ∨ fullJugs ∧ jugsAdmitted)

def partialClaim (p : Person) (fullJugs : Prop) (oilAdmitted : Prop) (jugsAdmitted : Prop) := p=«shmuel-(amora)» ∧ fullJugs ∧ ¬(oilAdmitted ↔ jugsAdmitted)

theorem necessaryOverlap (fullJugs : Prop) (oilAdmitted : Prop) (jugsAdmitted : Prop) : partialClaim «shmuel-(amora)» fullJugs oilAdmitted jugsAdmitted → overlap rava fullJugs oilAdmitted jugsAdmitted := by
  unfold overlap partialClaim at *
  grind

theorem vesselsAlone (fullJugs : Prop) (oilAdmitted : Prop) (jugsAdmitted : Prop) : jugsAdmitted → ¬oilAdmitted → (partialClaim «shmuel-(amora)» fullJugs oilAdmitted jugsAdmitted ↔ fullJugs) ∧ (overlap rava fullJugs oilAdmitted jugsAdmitted ↔ fullJugs) := by
  unfold overlap partialClaim at *
  grind

end Talmud.JugsOrJugfuls
