import VerifiedTalmud.Catalog

namespace Talmud.SpiceCriteria
open Catalog
set_option autoImplicit false

def criterion (p : Person) (r s q : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((q ↔ r ∧ s))

theorem shortfall (r s q : Prop) (x : criterion «rabbi-yishmael-b-elisha» r s q) : (r ∧ ¬q ↔ r ∧ ¬s) ∧ (s ∧ ¬q ↔ s ∧ ¬r) := by
  unfold criterion at *
  grind

theorem change (r s q : Prop) (x : criterion «rabbi-yishmael-b-elisha» r s q) : (criterion «rabbi-yishmael-b-elisha» (¬r) s q ↔ ¬s) ∧ (criterion «rabbi-yishmael-b-elisha» r (¬s) q ↔ ¬r) := by
  unfold criterion at *
  grind

end Talmud.SpiceCriteria
