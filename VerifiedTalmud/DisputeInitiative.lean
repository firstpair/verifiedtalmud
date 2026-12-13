import VerifiedTalmud.Catalog

namespace Talmud.DisputeInitiative
open Catalog
set_option autoImplicit false

def bar (p : Person) (a g w : Prop) := p=«rabbi-shimon-b-lakish» ∧ (a ∧ w ∧ ¬g)

theorem grievance (a g : Prop) : (bar «rabbi-shimon-b-lakish» a False True ∧ ¬ bar «rabbi-shimon-b-lakish» a g True) ↔ a ∧ g := by
  unfold bar at *
  grind

theorem reciprocal (a b : Prop) (h : a ∨ b) : (bar «rabbi-shimon-b-lakish» a False True ∨ bar «rabbi-shimon-b-lakish» b False True) ∧ ¬ bar «rabbi-shimon-b-lakish» a False False := by
  unfold bar at *
  grind

end Talmud.DisputeInitiative
