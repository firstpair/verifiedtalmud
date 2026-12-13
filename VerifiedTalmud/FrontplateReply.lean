import VerifiedTalmud.Catalog

namespace Talmud.FrontplateReply
open Catalog
set_option autoImplicit false

def stage (p : Person) (i f b : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (i ∨ f ∨ b)

theorem contrast (i f : Prop) : (stage «rabbi-yehoshua-b-hananyah» i f True ∧ ¬ stage «rabbi-yehoshua-b-hananyah» i f False) ↔ ¬i ∧ ¬f := by
  unfold stage at *
  grind

theorem common (i f : Prop) (x : i ∨ f) : stage «rabbi-yehoshua-b-hananyah» i f False ∧ stage «rabbi-yehoshua-b-hananyah» i f True ∧ ¬ stage «rabbi-yehoshua-b-hananyah» False False False := by
  unfold stage at *
  grind

end Talmud.FrontplateReply
