import VerifiedTalmud.Catalog

namespace Talmud.OmittedLentils
open Catalog

/- SOURCE: Nazir 9b:8–10.
MODELING: Rabbi Yohanan's challenge on Hezekiah's premises allows the easier lentils case to be left implicit. Test the argument from omission without attributing the conclusion unconditionally. -/

def silence (omitted : Prop) (included : Prop) := omitted → ¬included

def reply (p : Person) (omitted : Prop) (easier : Prop) (included : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (omitted ∧ easier → included)

theorem failureOfSilence (omitted : Prop) (easier : Prop) (included : Prop) : omitted → easier → reply «rabbi-yochanan-b-napacha» omitted easier included → ¬silence omitted included := by
  unfold silence reply at *
  grind

theorem residualAgreement (omitted : Prop) (easier : Prop) (included : Prop) : silence omitted included → reply «rabbi-yochanan-b-napacha» omitted easier included → omitted → ¬included ∧ ¬easier := by
  unfold silence reply at *
  grind

end Talmud.OmittedLentils
