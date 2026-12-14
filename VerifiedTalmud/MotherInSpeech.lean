import VerifiedTalmud.Catalog

namespace Talmud.MotherInSpeech
open Catalog

/- SOURCE: Kiddushin 31b:6.
MODELING: Model the question about Abaye’s quotations with two possible referents for mother. Birth and guardian mean he heard the words from the respective speaker. Assume the reported early loss excludes the former. -/

def report (p : Person) (said : Prop) (birth : Prop) := p=abaye ∧ said ∧ ¬birth

def ordinary (said : Prop) (birth : Prop) := said → birth

def extended (said : Prop) (birth : Prop) (guardian : Prop) := said → birth ∨ guardian

theorem restrictionFails (said : Prop) (birth : Prop) : report abaye said birth → ¬ordinary said birth := by
  unfold report ordinary at *
  grind

theorem forcedReferent (said : Prop) (birth : Prop) (guardian : Prop) : report abaye said birth → (extended said birth guardian ↔ guardian) := by
  unfold report extended at *
  grind

end Talmud.MotherInSpeech
