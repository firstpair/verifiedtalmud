import VerifiedTalmud.Catalog

namespace Talmud.PriestlyStanding
open Catalog
set_option autoImplicit false

def status (p : Person) (s k r : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((s → k ∧ ¬r))

theorem separate (s k r : Prop) (x : status «rabbi-elazar-b-pedat» s k r) (h : s) : ¬(k → r) ∧ k := by
  unfold status at *
  grind

theorem limit (k r : Prop) : (status «rabbi-elazar-b-pedat» True k r ∨ status «rabbi-elazar-b-pedat» True k (¬r)) ↔ k := by
  unfold status at *
  grind

end Talmud.PriestlyStanding
