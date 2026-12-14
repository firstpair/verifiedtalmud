import VerifiedTalmud.Catalog

namespace Talmud.ConditionalObservance
open Catalog

/- SOURCE: Nazir 13a:1.
MODELING: Model the two grounds for the single observance under Shimon’s proposed declaration. Do not decide viability or assume that silence substitutes for the declaration. -/

def declaration (p : Person) (viable : Prop) (obligatory : Prop) (voluntary : Prop) := p=«shimon-bar-yochai» ∧ (obligatory ↔ viable) ∧ (voluntary ↔ ¬viable)

theorem oneGround (viable : Prop) (obligatory : Prop) (voluntary : Prop) : declaration «shimon-bar-yochai» viable obligatory voluntary → (obligatory ∨ voluntary) ∧ ¬(obligatory ∧ voluntary) := by
  unfold declaration at *
  grind

theorem noDiagnosisFromObservance (viable : Prop) (obligatory : Prop) (voluntary : Prop) : declaration «shimon-bar-yochai» viable obligatory voluntary → declaration «shimon-bar-yochai» (¬viable) voluntary obligatory ∧ (voluntary ∨ obligatory) := by
  unfold declaration at *
  grind

end Talmud.ConditionalObservance
