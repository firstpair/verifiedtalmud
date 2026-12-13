import VerifiedTalmud.Catalog

namespace Talmud.DeclarationCounter
open Catalog

/- SOURCE: Sanhedrin 63a:8–10.
MODELING: Test the Gemara’s proposal that Rav adds an offering liability for a declaration against the Rabbis’ requirement of a deed. Keep the classification of speech explicit. -/

def declarationCounter (p : Person) (offering : Prop) (requiresAct : Prop) (speechCounts : Prop) := p=rav ∧ (offering → requiresAct → speechCounts)

theorem criterion (requiresAct : Prop) : declarationCounter rav True requiresAct False ↔ ¬requiresAct := by
  unfold declarationCounter at *
  grind

theorem consequence (offering : Prop) (requiresAct : Prop) (speechCounts : Prop) : ¬declarationCounter rav offering requiresAct speechCounts ↔ offering ∧ requiresAct ∧ ¬speechCounts := by
  unfold declarationCounter at *
  grind

end Talmud.DeclarationCounter
