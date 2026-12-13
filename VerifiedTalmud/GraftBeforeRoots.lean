import VerifiedTalmud.Catalog

namespace Talmud.GraftBeforeRoots
open Catalog
set_option autoImplicit false

def earlier (p : Person) (g r : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (g<r)

theorem concern (g r : Nat) (x : earlier «rabbi-yehudah-b-ilai» g r) : ¬ earlier «rabbi-yehudah-b-ilai» r g ∧ 1≤r-g := by
  unfold earlier at *
  grind

theorem delay (g r k : Nat) (x : earlier «rabbi-yehudah-b-ilai» g r) : earlier «rabbi-yehudah-b-ilai» (g+k) r ↔ k<r-g := by
  unfold earlier at *
  grind

end Talmud.GraftBeforeRoots
