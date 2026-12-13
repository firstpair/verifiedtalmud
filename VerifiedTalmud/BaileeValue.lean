import VerifiedTalmud.Catalog

namespace Talmud.BaileeValue
open Catalog
set_option autoImplicit false

def stake (p : Person) (d r : Nat) := p=«rava» ∧ (r<d)

theorem loss (d r : Nat) (x : stake «rava» d r) : d-r>0 ∧ r+(d-r)=d := by
  unfold stake at *
  grind

theorem release (d : Nat) : (stake «rava» d 0 ↔ 0<d) ∧ ¬ stake «rava» d d := by
  unfold stake at *
  grind

end Talmud.BaileeValue
