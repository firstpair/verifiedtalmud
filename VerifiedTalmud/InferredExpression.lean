import VerifiedTalmud.Catalog

namespace Talmud.InferredExpression
open Catalog

/- SOURCE: Sanhedrin 84a:3–4.
MODELING: Use Rava's answer to Adda as a limitation on verbal analogy when the term is available by inference alone. -/

def conditionRule (p : Person) (explicitWord : Prop) (inferred : Prop) (analogy : Prop) := p=rava ∧ (inferred ∧ ¬explicitWord → ¬analogy)

theorem inferenceAlone (explicitWord : Prop) (inferred : Prop) (analogy : Prop) : conditionRule rava explicitWord inferred analogy → inferred → analogy → explicitWord := by
  unfold conditionRule at *
  grind

theorem otherObjectionsPossible (explicitWord : Prop) (inferred : Prop) : explicitWord → conditionRule rava explicitWord inferred True ∧ conditionRule rava explicitWord inferred False := by
  unfold conditionRule at *
  grind

end Talmud.InferredExpression
