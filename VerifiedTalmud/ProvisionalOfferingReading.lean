import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalOfferingReading
open Catalog

/- SOURCE: Gittin 74a:2–4.
MODELING: Rabbi Yohanan identifies a practical difference between Rabbi Meir's suspended status and Rabbi Yose's doubt. Assume either reported classification. -/

def diagnosis (p : Person) (suspended : Prop) (doubt : Prop) (brings : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (suspended → ¬brings) ∧ (doubt → brings)

theorem incompatibleDescriptions (suspended : Prop) (doubt : Prop) (brings : Prop) : diagnosis «rabbi-yochanan-b-napacha» suspended doubt brings → ¬(suspended ∧ doubt) := by
  unfold diagnosis at *
  grind

theorem recoveringStatus (suspended : Prop) (doubt : Prop) (brings : Prop) : diagnosis «rabbi-yochanan-b-napacha» suspended doubt brings → suspended ∨ doubt → (brings ↔ doubt) ∧ (¬brings ↔ suspended) := by
  unfold diagnosis at *
  grind

end Talmud.ProvisionalOfferingReading
