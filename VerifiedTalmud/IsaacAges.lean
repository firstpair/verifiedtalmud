import VerifiedTalmud.Catalog

namespace Talmud.IsaacAges
open Catalog
set_option autoImplicit false

def ages (groom bride : Person) (m y : Nat) := groom=«isaac» ∧ bride=«rebecca» ∧ m=40 ∧ m+y=60

theorem elapsed (m y : Nat) (h : ages «isaac» «rebecca» m y) : y=20 ∧ m=2*y := by
  have distinct : «isaac» ≠ «rebecca» := by decide
  unfold ages at *
  grind

theorem comparison (m y d : Nat) (h : ages «isaac» «rebecca» m y) : (m+d < 60 ∧ 60≤m+2*d) ↔ 10≤d ∧ d<y := by
  have distinct : «isaac» ≠ «rebecca» := by decide
  unfold ages at *
  grind

end Talmud.IsaacAges
