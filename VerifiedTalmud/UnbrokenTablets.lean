import VerifiedTalmud.Catalog

namespace Talmud.UnbrokenTablets
open Catalog

/- SOURCE: Eruvin 54a:19–20.
MODELING: Compare the two counterfactual readings as conditionals under a common antecedent. Eliezer’s name is parenthesized in the original. -/

def freedom (p : Person) (intact : Prop) (ruled : Prop) := p=«rav-aha-b-yaakov» ∧ (intact → ¬ruled)

def memory (intact : Prop) (forgotten : Prop) := intact → ¬forgotten

theorem combinedConsequence (intact : Prop) (forgotten : Prop) (ruled : Prop) : freedom «rav-aha-b-yaakov» intact ruled → memory intact forgotten → ruled ∨ forgotten → ¬intact := by
  unfold freedom memory at *
  grind

theorem distinctLosses (intact : Prop) (forgotten : Prop) (ruled : Prop) : freedom «rav-aha-b-yaakov» intact ruled ∧ ¬memory intact forgotten ↔ intact ∧ forgotten ∧ ¬ruled := by
  unfold freedom memory at *
  grind

end Talmud.UnbrokenTablets
