import VerifiedTalmud.Catalog

namespace Talmud.EatingForm
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:1:9.
MODELING: Rabbi Yohanan's distinction as transmitted in Caesarea. Benefit means an inference from the form alone, leaving other verses and independent restrictions open. -/

def forms (p : Person) (active : Prop) (passive : Prop) (eatBan : Prop) (benefitInference : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (eatBan ↔ active ∨ passive) ∧ (benefitInference ↔ passive)

theorem independentEvidence (active : Prop) (passive : Prop) (eatBan : Prop) (benefitInference : Prop) : forms «rabbi-yochanan-b-napacha» active passive eatBan benefitInference → (eatBan ∧ ¬benefitInference ↔ active ∧ ¬passive) := by
  unfold forms at *
  grind

theorem coincidentCoverage (active : Prop) (passive : Prop) (eatBan : Prop) (benefitInference : Prop) : forms «rabbi-yochanan-b-napacha» active passive eatBan benefitInference → ((eatBan ↔ benefitInference) ↔ (active → passive)) := by
  unfold forms at *
  grind

end Talmud.EatingForm
