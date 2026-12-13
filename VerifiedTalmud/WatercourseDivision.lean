import VerifiedTalmud.Catalog

namespace Talmud.WatercourseDivision
open Catalog

/- SOURCE: Bava Kamma 61a:15–16.
MODELING: For the field boundary compare Shmuel's inclusion of pooled rain with Johanan's distribution channel, retaining the explicit all-the-more-so extension. -/

def broader (p : Person) (pooling : Prop) (channel : Prop) := p=«shmuel-(amora)» ∧ (pooling ∨ channel)

def narrower (p : Person) (channel : Prop) := p=«rabbi-yochanan-b-napacha» ∧ channel

theorem criticalSite (pooling : Prop) (channel : Prop) : broader «shmuel-(amora)» pooling channel ∧ ¬narrower «rabbi-yochanan-b-napacha» channel ↔ pooling ∧ ¬channel := by
  unfold broader narrower at *
  grind

theorem reclassification (pooling : Prop) (channel : Prop) : broader «shmuel-(amora)» pooling channel → (¬narrower «rabbi-yochanan-b-napacha» channel ↔ (narrower «rabbi-yochanan-b-napacha» True ∧ ¬channel)) := by
  unfold broader narrower at *
  grind

end Talmud.WatercourseDivision
