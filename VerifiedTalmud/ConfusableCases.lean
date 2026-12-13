import VerifiedTalmud.Catalog

namespace Talmud.ConfusableCases
open Catalog

/- SOURCE: Pesachim 72b:7–8.
MODELING: Nahman distinguishes two classes despite a shared lack of fitness. Reconstruct only the proposed mistake rationale. -/

def rule (p : Person) (unsuitable : Prop) (confusable : Prop) (exempt : Prop) := p=«rav-nachman-b-yaakov» ∧ (unsuitable → (exempt ↔ confusable))

theorem discriminatingEvidence (unsuitable : Prop) (confusable : Prop) (exempt : Prop) : rule «rav-nachman-b-yaakov» unsuitable confusable exempt → unsuitable → (¬exempt ↔ ¬confusable) := by
  unfold rule at *
  grind

theorem noUniformResult (unsuitable : Prop) (confusable : Prop) (exempt : Prop) : rule «rav-nachman-b-yaakov» unsuitable confusable exempt → unsuitable → ¬rule «rav-nachman-b-yaakov» unsuitable (¬confusable) exempt := by
  unfold rule
  by_cases h : confusable <;> grind

end Talmud.ConfusableCases
