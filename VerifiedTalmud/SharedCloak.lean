import VerifiedTalmud.Catalog

namespace Talmud.SharedCloak
open Catalog
set_option autoImplicit false

def division (w k a b : Nat) := (k≤w ∧ 2*b=k ∧ a+b=w)

theorem conserve (w k a b : Nat) (x : division w k a b) : a=b+(w-k) ∧ b≤a ∧ (a=b ↔ k=w) := by
  unfold division at *
  grind

theorem quarter (w k a b : Nat) (x : division w k a b) (h : 2*k=w) : 4*b=w ∧ a=3*b ∧ 4*a=3*w := by
  unfold division at *
  grind

end Talmud.SharedCloak
