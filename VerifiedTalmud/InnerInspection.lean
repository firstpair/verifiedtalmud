import VerifiedTalmud.Catalog

namespace Talmud.InnerInspection
open Catalog

/- SOURCE: Chullin 43b:2.
MODELING: Rabba's principle recalled by Abaye makes an internal check necessary. The narrative adds an internal positive result. Findings here mean an observation on that internal check. -/

def criterion (p : Person) (inside : Prop) (adequate : Prop) := p=«rabbah-b-nachmani» ∧ (adequate → inside)

def observation (inside : Prop) (findings : Prop) := findings → inside

theorem exteriorAlone (outside : Prop) (inside : Prop) (adequate : Prop) (findings : Prop) : criterion «rabbah-b-nachmani» inside adequate → observation inside findings → outside → ¬inside → ¬adequate ∧ ¬findings := by
  unfold criterion observation at *
  grind

theorem necessityOnly (inside : Prop) (findings : Prop) : observation inside findings → findings → criterion «rabbah-b-nachmani» inside True ∧ criterion «rabbah-b-nachmani» inside False := by
  unfold criterion observation at *
  grind

end Talmud.InnerInspection
