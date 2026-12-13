import VerifiedTalmud.Catalog

namespace Talmud.CrowdedCubits
open Catalog
set_option autoImplicit false

def density (p : Person) (a n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n=4*a)

theorem difference (a n b : Nat) (x : density «rabbi-yochanan-b-napacha» a n) (y : b=6*a) : b=n+2*a ∧ 2*b=3*n := by
  unfold density at *
  grind

theorem sameGroup (a b n : Nat) (x : density «rabbi-yochanan-b-napacha» a n) (y : n=6*b) : 2*a=3*b ∧ n % 12=0 := by
  unfold density at *
  grind

end Talmud.CrowdedCubits
