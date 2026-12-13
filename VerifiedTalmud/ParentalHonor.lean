import VerifiedTalmud.Catalog

namespace Talmud.ParentalHonor
open Catalog
set_option autoImplicit false

def honor (p : Person) (w d f : Prop) := p=«shimon-bar-yochai» ∧ ((d ↔ w) ∧ f)

theorem distinction (w d f : Prop) (x : honor «shimon-bar-yochai» w d f) : (¬(d ↔ f) ↔ ¬w) ∧ (d → f) := by
  unfold honor at *
  grind

theorem unconditional (d f : Prop) : (honor «shimon-bar-yochai» True d f ∨ honor «shimon-bar-yochai» False d f) ↔ f := by
  unfold honor at *
  grind

end Talmud.ParentalHonor
