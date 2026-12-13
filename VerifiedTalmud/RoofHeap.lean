import VerifiedTalmud.Catalog

namespace Talmud.RoofHeap
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:4:4.
MODELING: Jonah’s question treated as a proposed exclusive reading, compared with the inclusive response. No attribution of a final opinion to Jonah. -/

def exclusive (p : Person) (heap : Prop) (roof : Prop) := p=«rabbi-yonah» ∧ heap ∧ roof

def inclusive (heap : Prop) (roof : Prop) (field : Prop) := heap ∧ (roof ∨ field)

theorem discriminatingSite (heap : Prop) (roof : Prop) (field : Prop) : inclusive heap roof field ∧ ¬exclusive «rabbi-yonah» heap roof ↔ heap ∧ field ∧ ¬roof := by
  unfold exclusive inclusive at *
  grind

theorem oneWayExtension (heap : Prop) (roof : Prop) (field : Prop) : exclusive «rabbi-yonah» heap roof → inclusive heap roof field := by
  unfold exclusive inclusive at *
  grind

end Talmud.RoofHeap
