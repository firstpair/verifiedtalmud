import VerifiedTalmud.Catalog

namespace Talmud.RepentanceInferenceInterpretation
open Catalog

/- SOURCE: Menachot 109b:2–3.
MODELING: Model Nahman's proposed elimination of inadvertence and disqualifying service. Change means repentance is operative in the account. Treat the alternatives only as proposed here. -/

def reading (p : Person) (intentional : Prop) (service : Prop) (accepted : Prop) (change : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬intentional → ¬change) ∧ (service → ¬accepted)

theorem remainingClass (intentional : Prop) (service : Prop) (accepted : Prop) (change : Prop) : reading «rav-nachman-b-yaakov» intentional service accepted change → change → accepted → intentional ∧ ¬service := by
  unfold reading at *
  grind

theorem needForBothClues  : reading «rav-nachman-b-yaakov» False False True False ∧ reading «rav-nachman-b-yaakov» True True False True := by
  unfold reading at *
  grind

end Talmud.RepentanceInferenceInterpretation
