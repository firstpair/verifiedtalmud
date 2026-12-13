import VerifiedTalmud.Catalog

namespace Talmud.FitnessDelay
open Catalog
set_option autoImplicit false

def counts (p : Person) (s b : Prop) := p=«shimon-bar-yochai» ∧ (s ∧ b)

theorem required (s : Prop) (x : counts «shimon-bar-yochai» s True) : s ∧ ¬counts «shimon-bar-yochai» False True ∧ ¬counts «shimon-bar-yochai» s False := by
  unfold counts at *
  grind

theorem alone (s b : Prop) (x : counts «shimon-bar-yochai» s b) : ¬(s → counts «shimon-bar-yochai» s False) ∧ ¬(b → counts «shimon-bar-yochai» False b) := by
  unfold counts at *
  grind

end Talmud.FitnessDelay
