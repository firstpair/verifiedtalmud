import VerifiedTalmud.Catalog

namespace Talmud.MovableArk
open Catalog

/- SOURCE: Megillah 26b:13–14.
MODELING: Model Rava’s initial and revised conclusions for the wooden ark only. Movement in both states defeats this barrier under the objection. -/

def initial (p : Person) (fixed : Prop) (barrier : Prop) := p=rava ∧ (fixed → barrier)

def revised (p : Person) (barrier : Prop) (loaded : Prop) (emptyMove : Prop) := p=rava ∧ (loaded ∧ emptyMove → ¬barrier)

theorem hiddenPremise (fixed : Prop) (barrier : Prop) (loaded : Prop) (emptyMove : Prop) : initial rava fixed barrier → revised rava barrier loaded emptyMove → loaded → emptyMove → ¬fixed ∧ ¬barrier := by
  unfold initial revised at *
  grind

theorem limitsOfObservedMovement (fixed : Prop) (barrier : Prop) (loaded : Prop) (emptyMove : Prop) : initial rava fixed barrier → revised rava barrier loaded emptyMove → fixed → emptyMove → barrier ∧ ¬loaded := by
  unfold initial revised at *
  grind

end Talmud.MovableArk
