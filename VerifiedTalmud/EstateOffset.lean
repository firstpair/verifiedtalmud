import VerifiedTalmud.Catalog

namespace Talmud.EstateOffset
open Catalog
set_option autoImplicit false

def recover (p : Person) (d c x : Nat) := p=«rava» ∧ x≤d ∧ x≤c

theorem cap (d c x : Nat) : recover «rava» d c x ↔ x≤min d c := by
  unfold recover at *
  grind

theorem whole (d c : Nat) : recover «rava» d c d ↔ c≥d := by
  unfold recover at *
  grind

end Talmud.EstateOffset
