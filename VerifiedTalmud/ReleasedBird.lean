import VerifiedTalmud.Catalog

namespace Talmud.ReleasedBird
open Catalog

/- SOURCE: Kiddushin 57b:5.
MODELING: Rava rejects a commanded release that creates a stumbling block. The danger from release of a forbidden bird is an explicit bridge. -/

def rule (p : Person) (released : Prop) (hazard : Prop) := p=rava ∧ (released → ¬hazard)

def bridge (forbidden : Prop) (released : Prop) (hazard : Prop) := forbidden → released → hazard

theorem identifyStatus (forbidden : Prop) (released : Prop) (hazard : Prop) : rule rava released hazard → bridge forbidden released hazard → released → ¬forbidden := by
  unfold rule bridge at *
  grind

theorem loophole (forbidden : Prop) (released : Prop) (hazard : Prop) : rule rava released hazard → released → forbidden → ¬bridge forbidden released hazard := by
  unfold rule bridge at *
  grind

end Talmud.ReleasedBird
