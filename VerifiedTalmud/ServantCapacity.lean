import VerifiedTalmud.Catalog

namespace Talmud.ServantCapacity
open Catalog
set_option autoImplicit false

def staff (n : Nat) (b c : Prop) := ((b ↔ 2≤n) ∧ (c ↔ 3≤n))

theorem exact (n : Nat) (b c : Prop) (x : staff n b c) : b ∧ ¬c ↔ n=2 := by
  unfold staff at *
  grind

theorem increase (n : Nat) (b c d e : Prop) (x : staff n b c) (y : staff (n+1) d e) : (e ↔ b) ∧ (c → d) := by
  unfold staff at *
  grind

end Talmud.ServantCapacity
