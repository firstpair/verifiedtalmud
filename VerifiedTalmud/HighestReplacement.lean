import VerifiedTalmud.Catalog

namespace Talmud.HighestReplacement
open Catalog
set_option autoImplicit false

def deficit (a b : Nat) := 2 * max a b - (a+b)

theorem separate (a b : Nat) : deficit a b = a-b + (b-a) := by
  unfold deficit
  omega

theorem shift (a b n : Nat) : deficit (a+n) (b+n) = deficit a b := by
  rw [separate, separate]
  omega

end Talmud.HighestReplacement
