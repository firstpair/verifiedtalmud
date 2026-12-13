import VerifiedTalmud.Catalog

namespace Talmud.ContactTiming
open Catalog
set_option autoImplicit false

def purifies (p : Person) (o f : Prop) := p=«rava» ∧ o ∧ ¬f

theorem history (o f : Prop) : (purifies «rava» o f ↔ purifies «rava» (¬o) f) ↔ f := by
  unfold purifies at *
  grind

theorem objection (o : Prop) : ¬∃ r, (purifies «rava» o False ↔ r) ∧ (purifies «rava» (¬o) False ↔ r) := by
  unfold purifies at *
  grind

end Talmud.ContactTiming
