import VerifiedTalmud.Catalog

namespace Talmud.PluralReturn
open Catalog

/- SOURCE: Moed Katan 18a:4.
MODELING: Treat fulfillment of Abraham's inclusive plural prediction in Yohanan's argument as return of both named parties in the story. No claim of a general mechanism of causation. -/

def reading (p : Person) (abraham : Prop) (companion : Prop) (fulfilled : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (fulfilled ↔ abraham ∧ companion)

theorem singleReturn (abraham : Prop) (companion : Prop) (fulfilled : Prop) : reading «rabbi-yochanan-b-napacha» abraham companion fulfilled → abraham → (fulfilled ↔ companion) := by
  unfold reading at *
  grind

theorem directionOfInference (abraham : Prop) (companion : Prop) (fulfilled : Prop) : reading «rabbi-yochanan-b-napacha» abraham companion fulfilled → ¬fulfilled → companion → ¬abraham := by
  unfold reading at *
  grind

end Talmud.PluralReturn
