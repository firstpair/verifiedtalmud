import VerifiedTalmud.Catalog

namespace Talmud.WitnessOmissionChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:6:5.
MODELING: Use Aha's challenge about the missing bedridden qualification. Restrict to the effect of an instructed omission on credibility without deciding the reports about reversing the Mishnah. -/

def challenge (requested : Prop) (recorded : Prop) (credible : Prop) := requested ∧ ¬recorded → ¬credible

theorem whatCredibilityImplies (requested : Prop) (recorded : Prop) (credible : Prop) : challenge requested recorded credible → credible → ¬recorded → ¬requested := by
  unfold challenge at *
  grind

theorem preciseConflict (requested : Prop) (recorded : Prop) (credible : Prop) : requested → (¬challenge requested recorded credible ↔ ¬recorded ∧ credible) ∧ challenge requested True True ∧ challenge requested True False := by
  unfold challenge at *
  grind

end Talmud.WitnessOmissionChallenge
