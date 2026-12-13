import VerifiedTalmud.Catalog

namespace Talmud.HiddenFig
open Catalog
set_option autoImplicit false

def analogy (p : Person) (e m a : Prop) := p=«shimon-bar-yochai» ∧ (e ∨ m ∧ a)

theorem gain (e m : Prop) : (analogy «shimon-bar-yochai» e m True ∧ ¬ analogy «shimon-bar-yochai» e m False) ↔ ¬e ∧ m := by
  unfold analogy at *
  grind

theorem method (e a : Prop) : (analogy «shimon-bar-yochai» e True a ∧ ¬ analogy «shimon-bar-yochai» e False a) ↔ ¬e ∧ a := by
  unfold analogy at *
  grind

end Talmud.HiddenFig
