import VerifiedTalmud.Catalog

namespace Talmud.FourthBlessingRestart
open Catalog
set_option autoImplicit false

def restart (p : Person) (e b : Nat) := p=«rav» ∧ (b≤e)

theorem boundary (e b : Nat) (h : e<b) : restart «rav» (e+1) b ↔ b=e+1 := by
  unfold restart at *
  grind

theorem latest (e b k : Nat) (h : ¬ restart «rav» e b) : ¬ restart «rav» (e+k) b ↔ k<b-e := by
  unfold restart at *
  grind

end Talmud.FourthBlessingRestart
