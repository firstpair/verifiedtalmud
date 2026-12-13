import VerifiedTalmud.Catalog

namespace Talmud.HalfValueBond
open Catalog
set_option autoImplicit false

def bond (value debt : Nat) := value = 2*debt

theorem unique (v a b : Nat) (x : bond v a) (y : bond v b) : a=b ∧ v-a=a := by
  unfold bond at *
  grind

theorem increment (v a n : Nat) (x : bond v a) : bond (v+2*n) (a+n) ∧ ¬bond (v+2*n+1) (a+n) := by
  unfold bond at *
  grind

end Talmud.HalfValueBond
