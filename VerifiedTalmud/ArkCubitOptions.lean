import VerifiedTalmud.Catalog

namespace Talmud.ArkCubitOptions
open Catalog
set_option autoImplicit false

def ark (c h : Nat) := ((c=5 ∨ c=6) ∧ h=3*c+2)

theorem reconstruct (c h : Nat) (x : ark c h) : (20≤h ↔ c=6) ∧ h≤20 := by
  unfold ark at *
  grind

theorem shortfall (c h d : Nat) (x : ark c h) (k : c=5) : (20≤h+d ↔ 3≤d) := by
  unfold ark at *
  grind

end Talmud.ArkCubitOptions
