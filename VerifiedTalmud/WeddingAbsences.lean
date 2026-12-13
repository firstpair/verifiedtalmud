import VerifiedTalmud.Catalog

namespace Talmud.WeddingAbsences
open Catalog

/- SOURCE: Sotah 36b:16–18.
MODELING: Isolate the joint explanation of Muppim and Huppim. It invokes reciprocal absence, unlike the two competing explanations of Ard. -/

def joint (p : Person) (josephSaw : Prop) (benjaminSaw : Prop) := p=«joseph» ∧ ¬josephSaw ∧ ¬benjaminSaw

theorem reciprocity (josephSaw : Prop) (benjaminSaw : Prop) : ¬josephSaw → (joint «joseph» josephSaw benjaminSaw ↔ ¬benjaminSaw) := by
  unfold joint at *
  grind

theorem lossOfDirection (josephSaw : Prop) (benjaminSaw : Prop) : joint «joseph» josephSaw benjaminSaw ↔ joint «joseph» benjaminSaw josephSaw := by
  unfold joint at *
  grind

end Talmud.WeddingAbsences
