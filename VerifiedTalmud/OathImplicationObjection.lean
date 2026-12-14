import VerifiedTalmud.Catalog

namespace Talmud.OathImplicationObjection
open Catalog
set_option autoImplicit false

def answer (p : Person) (m o : Prop) := p=«rabbi-meir» ∧ (¬m ∧ o)

theorem difference (m o : Prop) (x : answer «rabbi-meir» m o) : m≠o ∧ ¬answer «rabbi-meir» o m := by
  unfold answer at *
  grind

theorem uniform (m : Prop) : ¬answer «rabbi-meir» m m ∧ (answer «rabbi-meir» m (¬m) ↔ ¬m) := by
  unfold answer at *
  grind

end Talmud.OathImplicationObjection
