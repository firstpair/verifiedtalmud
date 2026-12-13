import VerifiedTalmud.Catalog

namespace Talmud.CourtyardLocationArgument
open Catalog

/- SOURCE: Zevachim 60a:9–11.
MODELING: Reconstruct Rava's challenge to an unrestricted courtyard reading. A human-act requirement might explain repetition, but by itself would not force relocation to the altar. -/

def prediction (p : Person) (wholeArea : Prop) (humanAct : Prop) (repeatNeeded : Prop) (altarNeeded : Prop) := p=rava ∧ (wholeArea ∧ ¬humanAct → ¬repeatNeeded) ∧ (wholeArea ∧ humanAct → ¬altarNeeded)

theorem bothObservations (wholeArea : Prop) (humanAct : Prop) (repeatNeeded : Prop) (altarNeeded : Prop) : prediction rava wholeArea humanAct repeatNeeded altarNeeded → repeatNeeded → altarNeeded → ¬wholeArea := by
  unfold prediction at *
  grind

theorem incompleteEvidence (wholeArea : Prop) (humanAct : Prop) (repeatNeeded : Prop) (altarNeeded : Prop) : wholeArea → repeatNeeded → (prediction rava wholeArea humanAct repeatNeeded altarNeeded ↔ humanAct ∧ ¬altarNeeded) := by
  unfold prediction at *
  grind

end Talmud.CourtyardLocationArgument
