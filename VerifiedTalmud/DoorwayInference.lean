import VerifiedTalmud.Catalog

namespace Talmud.DoorwayInference
open Catalog

/- SOURCE: Eruvin 89a:11–13.
MODELING: Take the reported ability to transfer as evidence of at least one route. Compare the challenged wall inference with Rav Sheshet's doorway explanation. Allow routes to coexist. -/

def possibilities (access : Prop) (wall : Prop) (door : Prop) := access → wall ∨ door

def answer (p : Person) (access : Prop) (door : Prop) := p=«rav-sheshet» ∧ access ∧ door

theorem underdeterminedRoute (access : Prop) (door : Prop) : answer «rav-sheshet» access door → possibilities access True door ∧ possibilities access False door := by
  unfold possibilities answer at *
  grind

theorem whenInferenceWorks (access : Prop) (door : Prop) : access → ((∀ w : Prop, possibilities access w door → w) ↔ ¬door) := by
  unfold possibilities
  intro h
  constructor
  · intro f
    have := f False
    grind
  · grind

end Talmud.DoorwayInference
