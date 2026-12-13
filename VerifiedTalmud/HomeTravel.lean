import VerifiedTalmud.Catalog

namespace Talmud.HomeTravel
open Catalog
set_option autoImplicit false

def distance (h e : Nat) := ((h≤2000 ∧ 2000<e) ∨ (e≤2000 ∧ 2000<h))

theorem ordering (h e : Nat) (x : distance h e) : (h<e ↔ h≤2000) ∧ (h=e → False) := by
  unfold distance at *
  grind

theorem growth (h e k : Nat) (x : distance h e) : (distance (h+k) (e+k) ↔ k≤2000-min h e) := by
  unfold distance at *
  grind

end Talmud.HomeTravel
