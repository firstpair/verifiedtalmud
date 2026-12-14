import VerifiedTalmud.Catalog

namespace Talmud.PublicDebt
open Catalog

/- SOURCE: Sanhedrin 29b:6–7.
MODELING: Model Nahman's alternative explanation as admitting a public statement if debt or concern for appearances motivates it. No converse or formal admission. -/

def reading (p : Person) (says : Prop) (debt : Prop) (appearance : Prop) := p=«rav-nachman-b-yaakov» ∧ (says → debt ∨ appearance)

theorem unresolvedLiability (appearance : Prop) : appearance → reading «rav-nachman-b-yaakov» True True appearance ∧ reading «rav-nachman-b-yaakov» True False appearance := by
  unfold reading at *
  grind

theorem missingPremise (appearance : Prop) : (reading «rav-nachman-b-yaakov» True False appearance → False) ↔ ¬appearance := by
  unfold reading at *
  grind

end Talmud.PublicDebt
