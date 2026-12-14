import VerifiedTalmud.Catalog

namespace Talmud.PriorSusceptibility
open Catalog
set_option autoImplicit false

def reply (p : Person) (r s o : Prop) := p=«rava» ∧ ((o ↔ r ∧ ¬s))

theorem avoid (r s o : Prop) (x : reply «rava» r s o) : (s → ¬o) ∧ (o → r) := by
  unfold reply at *
  grind

theorem difference (r a b : Prop) (x : reply «rava» r False a) (h : reply «rava» r True b) : (a≠b ↔ r) := by
  unfold reply at *
  grind

end Talmud.PriorSusceptibility
