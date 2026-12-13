import VerifiedTalmud.Catalog

namespace Talmud.LeaningPressure
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:2:3.
MODELING: Yose’s argument from the ancients’ dispute as reported by Yohanan. The English says Sabbath in the last sentence where Hebrew says festival. Assume mere contact is permitted. -/

def challenge (p : Person) (prohibited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ prohibited

def bridge (weight : Prop) (prohibited : Prop) (touchBar : Prop) := prohibited ∧ ¬weight → touchBar

theorem pressureInference (weight : Prop) (prohibited : Prop) (touchBar : Prop) : challenge «rabbi-yochanan-b-napacha» prohibited → bridge weight prohibited touchBar → ¬touchBar → weight := by
  unfold challenge bridge at *
  grind

theorem counterfactualCost (weight : Prop) (prohibited : Prop) (touchBar : Prop) : challenge «rabbi-yochanan-b-napacha» prohibited → ¬weight → (bridge weight prohibited touchBar ↔ touchBar) := by
  unfold challenge bridge at *
  grind

end Talmud.LeaningPressure
