import VerifiedTalmud.Catalog

namespace Talmud.GehaziAtDoor
open Catalog
set_option autoImplicit false

def students (p : Person) (s c n : Nat) := p=«gechazi» ∧ (s=0 ∧ c<n)

theorem growth (s c n : Nat) (x : students «gechazi» s c n) : c<n-s ∧ 0<n := by
  unfold students at *
  grind

theorem expansion (s c n r : Nat) (x : students «gechazi» s c n) (h : n≤c+r) : 0<r ∧ n-s-c≤r := by
  unfold students at *
  grind

end Talmud.GehaziAtDoor
