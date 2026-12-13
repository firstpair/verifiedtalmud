import VerifiedTalmud.Catalog

namespace Talmud.ScrollOffset
open Catalog
set_option autoImplicit false

def distinctive (p : Person) (m w : Nat) := p=«rava» ∧ (m<w ∨ w<m)

theorem resize (m w k : Nat) : (distinctive «rava» (m+k) (w+k) ↔ distinctive «rava» m w) ∧ (¬distinctive «rava» (m+k) w ↔ m+k=w) := by
  unfold distinctive at *
  grind

theorem crossing (m w k : Nat) (x : m<w) : (¬distinctive «rava» (m+k) w ↔ k=w-m) ∧ distinctive «rava» (m+(w-m)+1) w := by
  unfold distinctive at *
  grind

end Talmud.ScrollOffset
