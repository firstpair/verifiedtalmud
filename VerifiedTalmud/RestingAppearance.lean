import VerifiedTalmud.Catalog

namespace Talmud.RestingAppearance
open Catalog

/- SOURCE: Chullin 21a:9.
MODELING: Rava's criterion for a recognizable deficit in the stated impurity classification, with other grounds outside scope. A finding requires visibility in the resting position. -/

def criterion (p : Person) (missing : Prop) (visible : Prop) (resting : Prop) := p=rava ∧ missing ∧ resting ∧ visible

theorem appearanceInsufficient (missing : Prop) (visible : Prop) (resting : Prop) : missing → visible → (¬criterion rava missing visible resting ↔ ¬resting) := by
  unfold criterion at *
  grind

theorem blindSpot (missing : Prop) (visible : Prop) (resting : Prop) : resting → ¬criterion rava missing visible resting → (missing → ¬visible) ∧ (visible → ¬missing) := by
  unfold criterion at *
  grind

end Talmud.RestingAppearance
