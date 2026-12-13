import VerifiedTalmud.Catalog

namespace Talmud.FacingAndLocation
open Catalog

/- SOURCE: Shabbat 62b:13–15.
MODELING: Isolate Rava's two successive restrictions on the first listed case. This tests textual inclusion, without inferring an economic outcome. -/

def firstLimit (facesBed : Prop) (listed : Prop) := listed → facesBed

def bothLimits (p : Person) (facesBed : Prop) (onGround : Prop) (listed : Prop) := p=rava ∧ (listed → facesBed ∧ onGround)

theorem extraRestriction (facesBed : Prop) (onGround : Prop) (listed : Prop) : firstLimit facesBed listed ∧ ¬bothLimits rava facesBed onGround listed ↔ listed ∧ facesBed ∧ ¬onGround := by
  unfold firstLimit bothLimits at *
  grind

theorem changingOrientation (onGround : Prop) (listed : Prop) : ¬(bothLimits rava True onGround listed ↔ bothLimits rava False onGround listed) ↔ onGround ∧ listed := by
  unfold bothLimits at *
  grind

end Talmud.FacingAndLocation
