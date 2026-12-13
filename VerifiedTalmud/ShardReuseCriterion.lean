import VerifiedTalmud.Catalog

namespace Talmud.ShardReuseCriterion
open Catalog

/- SOURCE: Chullin 14b:6–9.
MODELING: Restrict to fragments of formerly movable vessels. Compare usefulness for any task to Yehuda's original-use test and Abaye's proposed obstacle to transferring the argument. -/

def anyUse (similar : Prop) (otherUse : Prop) := similar ∨ otherUse

def restricted (p : Person) (similar : Prop) := p=«rabbi-yehudah-b-ilai» ∧ similar

def transfer (p : Person) (similar : Prop) (newKind : Prop) := p=abaye ∧ newKind ∧ ¬similar

theorem addedUses (similar : Prop) (otherUse : Prop) : anyUse similar otherUse ∧ ¬restricted «rabbi-yehudah-b-ilai» similar ↔ otherUse ∧ ¬similar := by
  unfold anyUse restricted at *
  grind

theorem whyTransferIsSeparate (similar : Prop) (otherUse : Prop) (newKind : Prop) : anyUse similar otherUse → ¬restricted «rabbi-yehudah-b-ilai» similar → (transfer abaye similar newKind ↔ newKind) := by
  unfold anyUse restricted transfer at *
  grind

end Talmud.ShardReuseCriterion
