import VerifiedTalmud.Catalog

namespace Talmud.DoughExtension
open Catalog

/- SOURCE: Sanhedrin 88a:13–14.
MODELING: Assume peah remains outstanding after smoothing. Compare the tithed grain remedy with Ishmael’s extension to dough, holding prior tithing fixed. -/

def late (p : Person) (outstanding : Prop) (tithed : Prop) := p=«rabbi-yishmael-b-elisha» ∧ outstanding ∧ tithed

def grain (outstanding : Prop) (dough : Prop) (tithed : Prop) := outstanding ∧ tithed ∧ ¬dough

theorem separatingCase (outstanding : Prop) (dough : Prop) (tithed : Prop) : late «rabbi-yishmael-b-elisha» outstanding tithed ∧ ¬grain outstanding dough tithed ↔ dough ∧ tithed ∧ outstanding := by
  unfold late grain at *
  grind

theorem processingAlone (outstanding : Prop) (dough : Prop) (tithed : Prop) : grain outstanding dough tithed → late «rabbi-yishmael-b-elisha» outstanding tithed ∧ ¬grain outstanding True tithed := by
  unfold late grain at *
  grind

end Talmud.DoughExtension
