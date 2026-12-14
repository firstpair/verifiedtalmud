import VerifiedTalmud.Catalog

namespace Talmud.TwoVisionFulfillment
open Catalog

/- SOURCE: Sanhedrin 39b:7–9.
MODELING: Use Rava's reading of completion in light of the two earlier predictions. Distinguish the conditional about safe return from Elijah's location prediction. -/

def first (returned : Prop) (prophetic : Prop) := returned → ¬prophetic

def both (p : Person) (returned : Prop) (prophetic : Prop) (place : Prop) := p=rava ∧ first returned prophetic ∧ place

theorem twoIndependentRequirements (returned : Prop) (prophetic : Prop) (place : Prop) : prophetic → (both rava returned prophetic place ↔ ¬returned ∧ place) := by
  unfold both first
  grind

theorem limitsOfTheSign (returned : Prop) (prophetic : Prop) (place : Prop) : returned → place → (both rava returned prophetic place ↔ ¬prophetic) := by
  unfold both first
  grind

end Talmud.TwoVisionFulfillment
