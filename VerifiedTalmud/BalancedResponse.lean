import VerifiedTalmud.Catalog

namespace Talmud.BalancedResponse
open Catalog

/- SOURCE: Sanhedrin 107b:15.
MODELING: Apply Shimon ben Elazar's paired directive in a binary model of distancing and drawing near. Compare it with merely avoiding total rejection. -/

def rule (p : Person) (leftReject : Prop) (rightReject : Prop) := p=«rabbi-shimon-b-elazar» ∧ leftReject ∧ ¬rightReject

def mild (leftReject : Prop) (rightReject : Prop) := ¬(leftReject ∧ rightReject)

theorem missingDirection (leftReject : Prop) (rightReject : Prop) : mild leftReject rightReject ∧ ¬rule «rabbi-shimon-b-elazar» leftReject rightReject ↔ ¬leftReject := by
  unfold rule mild at *
  grind

theorem orderMatters (leftReject : Prop) (rightReject : Prop) : ¬(leftReject ↔ rightReject) → (rule «rabbi-shimon-b-elazar» leftReject rightReject ↔ ¬rule «rabbi-shimon-b-elazar» rightReject leftReject) := by
  unfold rule at *
  grind

end Talmud.BalancedResponse
