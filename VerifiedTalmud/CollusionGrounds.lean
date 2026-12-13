import VerifiedTalmud.Catalog

namespace Talmud.CollusionGrounds
open Catalog
set_option autoImplicit false

def accounts (p : Person) (j d g : Prop) := p=«rava» ∧ (j ∧ d ∨ ¬j ∧ ¬g)

theorem reverse (d g : Prop) : (accounts «rava» True d g ∧ ¬ accounts «rava» False d g) ↔ d ∧ g := by
  unfold accounts at *
  grind

theorem overlap (d g : Prop) : (accounts «rava» True d g ↔ accounts «rava» False d g) ↔ (d ↔ ¬g) := by
  unfold accounts at *
  grind

end Talmud.CollusionGrounds
