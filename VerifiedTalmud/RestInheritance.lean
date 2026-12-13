import VerifiedTalmud.Catalog

namespace Talmud.RestInheritance
open Catalog

/- SOURCE: Zevachim 119a:13.
MODELING: Each flag denotes Jerusalem rather than Shiloh for its term. Compare the two unified readings only. -/

def first (restCity : Prop) (inheritCity : Prop) := ¬restCity ∧ ¬inheritCity

def second (p : Person) (restCity : Prop) (inheritCity : Prop) := p=«shimon-bar-yochai» ∧ restCity ∧ inheritCity

theorem sharedEntailment (restCity : Prop) (inheritCity : Prop) : first restCity inheritCity ∨ second «shimon-bar-yochai» restCity inheritCity ↔ (restCity ↔ inheritCity) := by
  unfold first second at *
  grind

theorem partialIdentification (restCity : Prop) (inheritCity : Prop) : first restCity inheritCity ∨ second «shimon-bar-yochai» restCity inheritCity → (second «shimon-bar-yochai» restCity inheritCity ↔ restCity) := by
  unfold first second at *
  grind

end Talmud.RestInheritance
