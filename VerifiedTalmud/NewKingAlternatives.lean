import VerifiedTalmud.Catalog

namespace Talmud.NewKingAlternatives
open Catalog

/- SOURCE: Eruvin 53a:8–9.
MODELING: Track the two grounds for reading new literally or of decrees. The text leaves the assignment to Rav and Shmuel unspecified. Flags represent support rather than historical fact. -/

def grounds (wordNew : Prop) (transition : Prop) (personCase : Prop) (decreeCase : Prop) := (personCase ↔ wordNew) ∧ (decreeCase ↔ ¬transition)

theorem doubleEvidence (wordNew : Prop) (transition : Prop) (personCase : Prop) (decreeCase : Prop) : grounds wordNew transition personCase decreeCase → (personCase ∧ decreeCase ↔ wordNew ∧ ¬transition) := by
  unfold grounds at *
  grind

theorem decisiveEvidence (wordNew : Prop) (transition : Prop) (personCase : Prop) (decreeCase : Prop) : grounds wordNew transition personCase decreeCase → (¬(personCase ↔ decreeCase) ↔ (wordNew ↔ transition)) := by
  unfold grounds at *
  grind

end Talmud.NewKingAlternatives
