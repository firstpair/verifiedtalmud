import VerifiedTalmud.Catalog

namespace Talmud.SpeechRemedies
open Catalog

/- SOURCE: Arakhin 15b:16–17.
MODELING: Compare the scholarly and other responses in Aha’s preventive reading with Hama’s proposed remedy after speech. Restrict to complying with the indicated branch. -/

def actions (scholar : Prop) (study : Prop) (humility : Prop) := (scholar ∧ study) ∨ (¬scholar ∧ humility)

def preventive (p : Person) (scholar : Prop) (study : Prop) (humility : Prop) (spoken : Prop) := p=«rabbi-aha-b-rabbi-hanina» ∧ ¬spoken ∧ ((scholar ∧ study) ∨ (¬scholar ∧ humility))

def remedial (scholar : Prop) (study : Prop) (humility : Prop) (spoken : Prop) := spoken ∧ ((scholar ∧ study) ∨ (¬scholar ∧ humility))

theorem temporalSplit (scholar : Prop) (study : Prop) (humility : Prop) (spoken : Prop) : preventive «rabbi-aha-b-rabbi-hanina» scholar study humility spoken → ¬remedial scholar study humility spoken := by
  unfold preventive remedial at *
  grind

theorem completeCases (scholar : Prop) (study : Prop) (humility : Prop) (spoken : Prop) : preventive «rabbi-aha-b-rabbi-hanina» scholar study humility spoken ∨ remedial scholar study humility spoken ↔ actions scholar study humility := by
  unfold actions preventive remedial at *
  grind

end Talmud.SpeechRemedies
