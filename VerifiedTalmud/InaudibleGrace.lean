import VerifiedTalmud.Catalog

namespace Talmud.InaudibleGrace
open Catalog

/- SOURCE: Berakhot 15b:15–18.
MODELING: Other denotes an inaudible recitation outside Shema. Contrast the initial and corrected versions of Yosef on fulfillment after the fact. Preferred indicates permission in advance. -/

def original (p : Person) (other : Prop) (valid : Prop) := p=«rav-yosef-b-chiyya» ∧ (other → ¬valid)

def corrected (p : Person) (other : Prop) (valid : Prop) := p=«rav-yosef-b-chiyya» ∧ (other → valid)

def grace (other : Prop) (valid : Prop) (preferred : Prop) := other ∧ valid ∧ ¬preferred

theorem objectionIdentifiesVersion (other : Prop) (valid : Prop) (preferred : Prop) : grace other valid preferred → corrected «rav-yosef-b-chiyya» other valid ∧ ¬original «rav-yosef-b-chiyya» other valid ∧ ¬(valid → preferred) := by
  unfold original corrected grace at *
  grind

theorem whyShemaStaysOpen (other : Prop) : ¬other → ∀ b : Prop, original «rav-yosef-b-chiyya» other b ∧ corrected «rav-yosef-b-chiyya» other b := by
  unfold original corrected at *
  grind

end Talmud.InaudibleGrace
