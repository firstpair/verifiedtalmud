import VerifiedTalmud.Catalog

namespace Talmud.TwoOrdersInterpretation
open Catalog

/- SOURCE: Niddah 63a:12–13.
MODELING: Model Abaye’s reconciliation of the two blocks applied in reverse. Labels describe membership in the earlier block under each ordering, rather than position within a block. -/

def reversal (p : Person) (normalFirst : Prop) (actualFirst : Prop) := p=abaye ∧ (actualFirst ↔ ¬normalFirst)

def one (actualFirst : Prop) (counts : Prop) := counts ↔ ¬actualFirst

def two (normalFirst : Prop) (counts : Prop) := counts ↔ normalFirst

theorem terminologyReconciled (normalFirst : Prop) (actualFirst : Prop) (counts : Prop) : reversal abaye normalFirst actualFirst → (one actualFirst counts ↔ two normalFirst counts) := by
  unfold reversal one two at *
  grind

theorem recoveringThePermutation (normalFirst : Prop) (actualFirst : Prop) (counts : Prop) : one actualFirst counts → two normalFirst counts → reversal abaye normalFirst actualFirst := by
  unfold reversal one two at *
  grind

end Talmud.TwoOrdersInterpretation
