import VerifiedTalmud.Catalog

namespace Talmud.OwnershipRisk
open Catalog
set_option autoImplicit false

def concern (p : Person) (o w : Prop) := p=«rav» ∧ (¬o ∨ w)

theorem residual (o w : Prop) (a : o) : concern «rav» o w ↔ w := by
  unfold concern at *
  grind

theorem change (w : Prop) : concern «rav» False w ∧ ¬concern «rav» True w ↔ ¬w := by
  unfold concern at *
  grind

end Talmud.OwnershipRisk
