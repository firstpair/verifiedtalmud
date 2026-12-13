import VerifiedTalmud.Catalog

namespace Talmud.PreviousConsecration
open Catalog

/- SOURCE: Shabbat 148b:14–15.
MODELING: Test the proposed evidence for Yohanan’s Sabbath consecration ruling against enrollment in a previously consecrated offering. Restrict to these two explanations of one acquisition. -/

def explained (p : Person) (newAct : Prop) (enrollment : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (newAct ∨ enrollment) ∧ ¬(newAct ∧ enrollment)

theorem residualProof (newAct : Prop) (enrollment : Prop) : explained «rabbi-yochanan-b-napacha» newAct enrollment → (¬enrollment ↔ newAct) := by
  unfold explained at *
  grind

theorem alternativeSuffices  : explained «rabbi-yochanan-b-napacha» False True ∧ explained «rabbi-yochanan-b-napacha» True False ∧ ¬explained «rabbi-yochanan-b-napacha» True True := by
  unfold explained at *
  grind

end Talmud.PreviousConsecration
