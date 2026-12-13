import VerifiedTalmud.Catalog

namespace Talmud.BeltMixtures
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:3:3.
MODELING: Test mixture in the common belt and two high-priestly contexts. Both agree about the high priest regardless of date. -/

def rabbiView (p : Person) (high : Prop) (atonement : Prop) := p=rabi ∧ (¬high ∨ ¬atonement)

def elazarView (p : Person) (high : Prop) (atonement : Prop) := p=«rabbi-elazar-b-shimon» ∧ high ∧ ¬atonement

theorem disputedOffice (high : Prop) (atonement : Prop) : rabbiView rabi high atonement ∧ ¬elazarView «rabbi-elazar-b-shimon» high atonement ↔ ¬high := by
  unfold rabbiView elazarView at *
  grind

theorem sharedException (high : Prop) (atonement : Prop) : high → (¬rabbiView rabi high atonement ∧ ¬elazarView «rabbi-elazar-b-shimon» high atonement ↔ atonement) := by
  unfold rabbiView elazarView at *
  grind

end Talmud.BeltMixtures
