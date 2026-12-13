import VerifiedTalmud.Catalog

namespace Talmud.SilentGift
open Catalog

/- SOURCE: Chullin 39b:15–16.
MODELING: Compare acquisition through an intermediary on the initial silence reading and Rabban Shimon ben Gamliel's retrospective reading. Limit to an eventual protest. -/

def initial (silent : Prop) (laterProtest : Prop) (accepted : Prop) := silent ∧ laterProtest ∧ accepted

def retro (p : Person) (silent : Prop) (laterProtest : Prop) (accepted : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ silent ∧ laterProtest ∧ ¬accepted

theorem evidenceIsShared (silent : Prop) (laterProtest : Prop) (accepted : Prop) : (initial silent laterProtest accepted ∨ retro «rabban-shimon-b-gamliel-(ii)» silent laterProtest accepted) ↔ silent ∧ laterProtest := by
  unfold initial retro at *
  grind

theorem distinctPredictions (silent : Prop) (laterProtest : Prop) (accepted : Prop) : silent → laterProtest → (¬accepted ↔ retro «rabban-shimon-b-gamliel-(ii)» silent laterProtest accepted ∧ ¬initial silent laterProtest accepted) := by
  unfold initial retro at *
  grind

end Talmud.SilentGift
