import VerifiedTalmud.Catalog

namespace Talmud.WarpWoofScales
open Catalog
set_option autoImplicit false

def targets (a b n : Nat) := (a=5*n ∧ b=10*n)

theorem conversion (a b n : Nat) (x : targets a b n) : b=2*a ∧ 2*b=20*n := by
  unfold targets at *
  grind

theorem confusion (a b n : Nat) (x : targets a b n) (y : n>0) : 2*a=b ∧ a<b ∧ b<2*b := by
  unfold targets at *
  grind

end Talmud.WarpWoofScales
