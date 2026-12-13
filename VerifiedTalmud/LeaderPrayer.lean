import VerifiedTalmud.Catalog

namespace Talmud.LeaderPrayer
open Catalog
set_option autoImplicit false

def restriction (p : Person) (i a r : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((i ∧ a → r))

theorem answer (i a r : Prop) (x : restriction «rabbi-elazar-b-pedat» i a r) (n : ¬r) : (i → ¬a) ∧ (a → ¬i) := by
  unfold restriction at *
  grind

theorem limits (i r : Prop) : (restriction «rabbi-elazar-b-pedat» i True r ↔ ¬i ∨ r) ∧ restriction «rabbi-elazar-b-pedat» i False r := by
  unfold restriction at *
  grind

end Talmud.LeaderPrayer
