import VerifiedTalmud.Catalog

namespace Talmud.MinorDelay
open Catalog
set_option autoImplicit false

def reply (p : Person) (k s m : Prop) := p=«rav-pappa» ∧ (k ∨ s ∧ ¬m)

theorem limited (s m : Prop) : reply «rav-pappa» False s m ↔ s ∧ ¬m := by
  unfold reply at *
  grind

theorem essential (k s m : Prop) : (reply «rav-pappa» k s m ∧ ¬reply «rav-pappa» k s True) ↔ ¬k ∧ s ∧ ¬m := by
  unfold reply at *
  grind

end Talmud.MinorDelay
