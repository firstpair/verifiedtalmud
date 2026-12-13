import VerifiedTalmud.Catalog

namespace Talmud.PairedUtensils
open Catalog

/- SOURCE: Avodah Zarah 76a:7–9.
MODELING: Test Abaye’s proposal that the two teachings supply each other’s omissions. Rava challenges the editorial distribution. Model recovery of both requirements from the combined texts only. -/

def complete (p : Person) (heatHere : Prop) (boilHere : Prop) (heatThere : Prop) (boilThere : Prop) := p=abaye ∧ ((heatHere ∨ heatThere) ∧ (boilHere ∨ boilThere))

theorem criterion (heatHere : Prop) (boilHere : Prop) (heatThere : Prop) (boilThere : Prop) : complete abaye heatHere boilHere heatThere boilThere ↔ complete abaye (heatHere ∨ heatThere) (boilHere ∨ boilThere) False False := by
  unfold complete at *
  grind

theorem consequence (heatHere : Prop) (boilHere : Prop) (heatThere : Prop) (boilThere : Prop) (h : heatHere ∧ boilHere) : complete abaye heatHere boilHere heatThere boilThere ↔ complete abaye heatHere boilHere False False := by
  unfold complete at *
  grind

end Talmud.PairedUtensils
