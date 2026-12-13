import VerifiedTalmud.Catalog

namespace Talmud.PromisedField
open Catalog
set_option autoImplicit false

def argument (p : Person) (u s b : Prop) := p=«rava» ∧ ((b ↔ ¬s ∨ u))

theorem specified (u s b : Prop) (x : argument «rava» u s b) (y : s) : b ↔ u := by
  unfold argument at *
  grind

theorem scope (u : Prop) : argument «rava» u False True ∧ (¬argument «rava» u True True ↔ ¬u) := by
  unfold argument at *
  grind

end Talmud.PromisedField
