import VerifiedTalmud.Catalog

namespace Talmud.MillClearance
open Catalog
set_option autoImplicit false

def clearance (l u : Nat) := (l+1=u ∧ 3≤l)

theorem upper (l u : Nat) (x : l+1=u) : clearance l u ↔ 4≤u := by
  unfold clearance at *
  grind

theorem shift (l u k : Nat) (x : clearance l u) : clearance (l-k) (u-k) ↔ k+3≤l := by
  unfold clearance at *
  grind

end Talmud.MillClearance
