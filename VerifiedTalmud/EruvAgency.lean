import VerifiedTalmud.Catalog

namespace Talmud.EruvAgency
open Catalog

/- SOURCE: Eruvin 81b:11–13.
MODELING: Model Shmuel's three distinctions jointly for householder or baker, coin or utensil and the two specified forms of request. No independent defect is present. -/

def acquired (p : Person) (baker : Prop) (money : Prop) (appoint : Prop) := p=«shmuel-(amora)» ∧ (¬baker ∨ ¬money ∨ appoint)

theorem necessaryCombinationForFailure (baker : Prop) (money : Prop) (appoint : Prop) : ¬acquired «shmuel-(amora)» baker money appoint ↔ baker ∧ money ∧ ¬appoint := by
  unfold acquired at *
  grind

theorem effectOfWording (baker : Prop) (money : Prop) : ¬(acquired «shmuel-(amora)» baker money False ↔ acquired «shmuel-(amora)» baker money True) ↔ baker ∧ money := by
  unfold acquired at *
  grind

end Talmud.EruvAgency
