import VerifiedTalmud.Catalog

namespace Talmud.SevenWall
open Catalog
set_option autoImplicit false

def opening (u b : Nat) := (b≤7*u ∧ 7*u-b<4*u)

theorem threshold (u b : Nat) (h : b≤7*u) : opening u b ↔ 3*u<b := by
  unfold opening at *
  grind

theorem between (u : Nat) (h : 2≤u) : opening u (3*u+1) ∧ 3*u+1<4*u ∧ ¬ opening u (3*u) := by
  unfold opening at *
  grind

end Talmud.SevenWall
