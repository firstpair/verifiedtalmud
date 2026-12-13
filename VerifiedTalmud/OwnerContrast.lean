import VerifiedTalmud.Catalog

namespace Talmud.OwnerContrast
open Catalog
set_option autoImplicit false

def valid (p : Person) (o s : Prop) := p=«rav» ∧ ((o ∧ ¬s) ∨ (¬o ∧ s))

theorem change (o s : Prop) : valid «rav» o s ↔ ¬valid «rav» (¬o) s := by
  unfold valid at *
  grind

theorem both (o s : Prop) : valid «rav» o s ↔ valid «rav» (¬o) (¬s) := by
  unfold valid at *
  grind

end Talmud.OwnerContrast
