import VerifiedTalmud.Catalog

namespace Talmud.StageEvidence
open Catalog

/- SOURCE: Niddah 47b:2.
MODELING: Represent Rabbi Shimon's three implications, without assuming their converses or that every observation belongs to a reported stage. -/

def signs (p : Person) (early : Prop) (middle : Prop) (later : Prop) (hairs : Prop) (flattened : Prop) := p=«shimon-bar-yochai» ∧ (early → ¬hairs) ∧ (middle → hairs) ∧ (later → flattened)

theorem mutualExclusion (early : Prop) (middle : Prop) (later : Prop) (hairs : Prop) (flattened : Prop) : signs «shimon-bar-yochai» early middle later hairs flattened → ¬(early ∧ middle) := by
  unfold signs at *
  grind

theorem eliminationFromFindings (early : Prop) (middle : Prop) (later : Prop) (hairs : Prop) (flattened : Prop) : signs «shimon-bar-yochai» early middle later hairs flattened → early ∨ middle ∨ later → ¬flattened → hairs → middle := by
  unfold signs at *
  grind

end Talmud.StageEvidence
