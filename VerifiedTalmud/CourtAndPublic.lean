import VerifiedTalmud.Catalog

namespace Talmud.CourtAndPublic
open Catalog

/- SOURCE: Sanhedrin 8a:6.
MODELING: Use Simlai's paired instructions as criteria for these two duties alone. Do not choose between the attributions of the following extent gloss. -/

def paired (p : Person) (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) := p=«rabbi-simlai» ∧ (publicOK ↔ respect) ∧ (judgeOK ↔ patient)

theorem oneFailure (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) : paired «rabbi-simlai» respect patient publicOK judgeOK → (¬(publicOK ↔ judgeOK) ↔ ¬(respect ↔ patient)) := by
  unfold paired at *
  grind

theorem asymmetricExample (respect : Prop) (patient : Prop) (publicOK : Prop) (judgeOK : Prop) : paired «rabbi-simlai» respect patient publicOK judgeOK → respect → ¬patient → publicOK ∧ ¬(publicOK → judgeOK) := by
  unfold paired at *
  grind

end Talmud.CourtAndPublic
