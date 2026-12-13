import VerifiedTalmud.Catalog

namespace Talmud.BirdInventory
open Catalog
set_option autoImplicit false

def inventory (z n t : Nat) := (z+20+1+2=24 ∧ n=20*3+2+2 ∧ t=24*4)

theorem counts (z n t : Nat) (x : inventory z n t) : z=1 ∧ n=64 := by
  unfold inventory at *
  grind

theorem fraction (z n t : Nat) (x : inventory z n t) : n+n+n=t+t ∧ t-n=32 := by
  unfold inventory at *
  grind

end Talmud.BirdInventory
