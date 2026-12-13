import VerifiedTalmud.Catalog

namespace Talmud.KoyAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 2:6:8.
MODELING: Test whether the six separately binding vow examples can all be explained by simple truth of the condition in a single classification. Do not infer the animal actually has contrary properties. -/

def both (wild : Prop) (domestic : Prop) := wild ∧ domestic

def neither (wild : Prop) (domestic : Prop) := ¬wild ∧ ¬domestic

theorem mixedClassification (wild : Prop) (domestic : Prop) : ¬both wild domestic ∧ ¬neither wild domestic ↔ (wild ↔ ¬domestic) := by
  unfold both neither at *
  grind

theorem noTruthonlyExplanation  : ¬∃ w d : Prop, both w d ∧ neither w d := by
  rintro ⟨w,d,⟨h,_⟩,n,_⟩
  exact n h

end Talmud.KoyAlternatives
