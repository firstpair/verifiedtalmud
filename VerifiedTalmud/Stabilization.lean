import VerifiedTalmud.Catalog

namespace Talmud.Stabilization
open Catalog
set_option autoImplicit false

def stabilize (a b : Nat) := (b≤a ∧ a≤b)

theorem support (a b c : Nat) (x : stabilize a b) (h : a<c) : b<c ∧ c-b=c-a := by
  unfold stabilize at *
  grind

theorem successive (a b c : Nat) (x : stabilize a b) (y : stabilize b c) : stabilize a c ∧ c=a ∧ ¬c<a := by
  unfold stabilize at *
  grind

end Talmud.Stabilization
