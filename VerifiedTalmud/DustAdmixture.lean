import VerifiedTalmud.Catalog

namespace Talmud.DustAdmixture
open Catalog
set_option autoImplicit false

def unmixed (p : Person) (i f : Prop) := p=«shimon-bar-yochai» ∧ (¬i ∧ ¬f)

theorem timing (i f : Prop) : unmixed «shimon-bar-yochai» i f ↔ unmixed «shimon-bar-yochai» f i := by
  unfold unmixed at *
  grind

theorem cumulative (i f : Prop) : (unmixed «shimon-bar-yochai» False f ∧ ¬unmixed «shimon-bar-yochai» i f) ↔ i ∧ ¬f := by
  unfold unmixed at *
  grind

end Talmud.DustAdmixture
