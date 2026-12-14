import VerifiedTalmud.Catalog

namespace Talmud.StainInterval
open Catalog

/- SOURCE: Niddah 10a:7.
MODELING: For the disputed interval compare the proposed test from an actual sighting with Yohanan’s requirement of established status. Model each as decisive within this dispute only. -/

def first (actual : Prop) (stain : Prop) := stain ↔ actual

def yohanan (p : Person) (established : Prop) (stain : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (stain ↔ established)

theorem counterfactualGap (actual : Prop) (established : Prop) (stain : Prop) : actual → ¬established → (first actual stain ∧ ¬yohanan «rabbi-yochanan-b-napacha» established stain ↔ stain) := by
  unfold first yohanan at *
  grind

theorem coincidence (actual : Prop) (established : Prop) (stain : Prop) : (actual ↔ established) → (first actual stain ↔ yohanan «rabbi-yochanan-b-napacha» established stain) := by
  unfold first yohanan at *
  grind

end Talmud.StainInterval
