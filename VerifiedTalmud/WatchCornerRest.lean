import VerifiedTalmud.Catalog

namespace Talmud.WatchCornerRest
open Catalog
set_option autoImplicit false

def layout (i o : Nat) := (i+o=4+4 ∧ i≤4 ∧ o≤4)

theorem balance (i o : Nat) (h : layout i o) : i=o ∧ 5+i=9 := by
  unfold layout at *
  grind

theorem loss (i o : Nat) (h : layout i o) (k : Nat) (j : k<o) : i+k<8 ∧ 5+5+i+k<18 := by
  unfold layout at *
  grind

end Talmud.WatchCornerRest
