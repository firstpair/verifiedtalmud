import VerifiedTalmud.Catalog

namespace Talmud.NahumImages
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:1:5.
MODELING: For Nahum’s covering episode separate seeing an image from directing one’s gaze. His epithet concerns deliberate looking, not the separate question about hearing. -/

def account (p : Person) (covered : Prop) (looks : Prop) (sees : Prop) := p=«nahum-the-man-of-the-most-holy» ∧ ¬looks ∧ (covered → ¬sees)

theorem coverageRequired (covered : Prop) (looks : Prop) (sees : Prop) : account «nahum-the-man-of-the-most-holy» covered looks sees → sees → ¬covered ∧ ¬looks := by
  unfold account at *
  grind

theorem additionalPrecaution (covered : Prop) : account «nahum-the-man-of-the-most-holy» covered False True ↔ ¬covered := by
  unfold account at *
  grind

end Talmud.NahumImages
