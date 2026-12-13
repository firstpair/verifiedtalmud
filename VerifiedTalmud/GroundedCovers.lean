import VerifiedTalmud.Catalog

namespace Talmud.GroundedCovers
open Catalog

/- SOURCE: Shabbat 126b:6–8.
MODELING: Apply Rabbi Yohanan's utensil requirement throughout. Ground means a true ground cover, attached means a cover of a vessel fixed to the ground. Model the additional decree against Rabbi Yose's distinction. -/

def decree (usable : Prop) (ground : Prop) (attached : Prop) (handle : Prop) := usable ∧ ((ground ∨ attached) → handle)

def distinction (p : Person) (usable : Prop) (ground : Prop) (handle : Prop) := p=«rabbi-yose-b-chalafta» ∧ usable ∧ (ground → handle)

theorem narrowDisagreement (usable : Prop) (ground : Prop) (attached : Prop) (handle : Prop) : distinction «rabbi-yose-b-chalafta» usable ground handle ∧ ¬decree usable ground attached handle ↔ usable ∧ ¬ground ∧ attached ∧ ¬handle := by
  unfold decree distinction at *
  grind

theorem whenAddingAHandleHelps (usable : Prop) (ground : Prop) (attached : Prop) : (distinction «rabbi-yose-b-chalafta» usable ground True ∧ ¬distinction «rabbi-yose-b-chalafta» usable ground False ∧ decree usable ground attached True ∧ ¬decree usable ground attached False) ↔ usable ∧ ground := by
  unfold decree distinction at *
  grind

end Talmud.GroundedCovers
