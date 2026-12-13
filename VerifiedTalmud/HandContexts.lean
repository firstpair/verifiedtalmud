import VerifiedTalmud.Catalog

namespace Talmud.HandContexts
open Catalog
set_option autoImplicit false

def immersion (p : Person) (i s r : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((s ∧ i) ∨ (¬s ∧ r))

theorem difference (i r : Prop) : (immersion «rabbi-elazar-b-pedat» i True r ↔ ¬immersion «rabbi-elazar-b-pedat» i False r) ↔ (i ↔ ¬r) := by
  unfold immersion at *
  grind

theorem diagnostic (i s r : Prop) (x : i ↔ ¬r) : (immersion «rabbi-elazar-b-pedat» i s r ↔ i) ↔ s := by
  unfold immersion at *
  grind

end Talmud.HandContexts
