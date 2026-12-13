import VerifiedTalmud.Catalog

namespace Talmud.DoughRecovery
open Catalog
set_option autoImplicit false

def doubt (p : Person) (s r y : Prop) := p=«rabbi-elazar-b-pedat» ∧ (s ∧ r ∧ ¬y)

theorem issue (s r y : Prop) (x : doubt «rabbi-elazar-b-pedat» s r y) : s ∧ ¬(s → y) ∧ (r ↔ ¬y) := by
  unfold doubt at *
  grind

theorem uniform (s r y c : Prop) (x : doubt «rabbi-elazar-b-pedat» s r y) : ¬((r ↔ c) ∧ (y ↔ c)) := by
  unfold doubt at *
  grind

end Talmud.DoughRecovery
