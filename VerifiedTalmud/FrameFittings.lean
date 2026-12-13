import VerifiedTalmud.Catalog

namespace Talmud.FrameFittings
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:1:22.
MODELING: Compare the simple frame conditions with the additional fittings in Lakish’s description, assuming all other elements except the door present. -/

def basic (uprights : Prop) (top : Prop) := uprights ∧ top

def ready (p : Person) (uprights : Prop) (top : Prop) (hinge : Prop) (socket : Prop) := p=«rabbi-shimon-b-lakish» ∧ uprights ∧ top ∧ hinge ∧ socket

theorem deficit (uprights : Prop) (top : Prop) (hinge : Prop) (socket : Prop) : basic uprights top → (¬ready «rabbi-shimon-b-lakish» uprights top hinge socket ↔ ¬hinge ∨ ¬socket) := by
  unfold basic ready at *
  grind

theorem oneRepair (uprights : Prop) (top : Prop) (hinge : Prop) (socket : Prop) : ¬ready «rabbi-shimon-b-lakish» uprights top hinge socket ∧ ready «rabbi-shimon-b-lakish» uprights top True socket ↔ basic uprights top ∧ socket ∧ ¬hinge := by
  unfold basic ready at *
  grind

end Talmud.FrameFittings
