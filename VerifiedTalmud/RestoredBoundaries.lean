import VerifiedTalmud.Catalog

namespace Talmud.RestoredBoundaries
open Catalog

/- SOURCE: Chullin 68b:10–13.
MODELING: Compare Yohanan's general restoration argument with the objection for flesh that crossed its permitted boundary. Special refers to the expressly distinguished sin offering. -/

def general (p : Person) (returned : Prop) (special : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (returned → (allowed ↔ ¬special))

def objection (flesh : Prop) (allowed : Prop) := flesh → ¬allowed

theorem discriminatingItem (returned : Prop) (special : Prop) (flesh : Prop) (allowed : Prop) : general «rabbi-yochanan-b-napacha» returned special allowed → returned → (¬objection flesh allowed ↔ flesh ∧ ¬special) := by
  unfold general objection at *
  grind

theorem limitedPrecedent (special : Prop) : ¬special → general «rabbi-yochanan-b-napacha» True special True ∧ objection False True ∧ ¬objection True True := by
  unfold general objection at *
  grind

end Talmud.RestoredBoundaries
