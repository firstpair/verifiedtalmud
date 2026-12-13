import VerifiedTalmud.Catalog

namespace Talmud.BlockedEntranceObjections
open Catalog

/- SOURCE: Bava Batra 11b:12.
MODELING: Restrict to an earlier entrance now sealed. Compare an unconditional no-objection reading with Rava's distinction based on removal of doorposts. -/

def plain (reopen : Prop) (object : Prop) := reopen → ¬object

def qualified (p : Person) (reopen : Prop) (postsRemoved : Prop) (object : Prop) := p=rava ∧ (reopen → (object ↔ postsRemoved))

theorem objectionRecognized (reopen : Prop) (postsRemoved : Prop) (object : Prop) : qualified rava reopen postsRemoved object → (¬plain reopen object ↔ reopen ∧ postsRemoved) := by
  unfold plain qualified at *
  grind

theorem twoReportsReconciled (reopen : Prop) (postsRemoved : Prop) (object : Prop) : reopen → (plain reopen object ∧ qualified rava reopen postsRemoved object ↔ ¬postsRemoved ∧ ¬object) := by
  unfold plain qualified at *
  grind

end Talmud.BlockedEntranceObjections
