import VerifiedTalmud.Catalog

namespace Talmud.SamsonDistance
open Catalog
set_option autoImplicit false

def range (p : Person) (d s r : Nat) := p=«samson» ∧ (0<d ∧ (s=d ∨ r=d))

theorem locate (d s r : Nat) (x : range «samson» d s r) (y : s<d) : r=d ∧ s<r := by
  unfold range at *
  grind

theorem ambiguity (d s r : Nat) (x : range «samson» d s r) : range «samson» d r s ∧ ((s=d ∧ r=d) ↔ s=r) := by
  unfold range at *
  grind

end Talmud.SamsonDistance
