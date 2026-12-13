import VerifiedTalmud.Catalog

namespace Talmud.TribalSearch
open Catalog
set_option autoImplicit false

def bound (p : Person) (d j r : Nat) := p=«abaye» ∧ (d≤r ∧ r<j)

theorem stopping (d j r : Nat) (x : bound «abaye» d j r) : d+1≤j ∧ ¬(j≤d) := by
  unfold bound at *
  grind

theorem tight (j r : Nat) (h : r<j) : bound «abaye» r j r ∧ ¬bound «abaye» j j r := by
  unfold bound at *
  grind

end Talmud.TribalSearch
