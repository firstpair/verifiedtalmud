import VerifiedTalmud.Catalog

namespace Talmud.FurnaceStanzas
open Catalog
set_option autoImplicit false

def voices (p : Person) (r l n : Nat) := p=«chananiah-mishael-and-azariah» ∧ (l=4*r ∧ n=6*r)

theorem difference (r l n : Nat) (h : voices «chananiah-mishael-and-azariah» r l n) : n-l=2*r ∧ n+n=3*l := by
  unfold voices at *
  grind

theorem pair (r l n : Nat) (h : voices «chananiah-mishael-and-azariah» r l n) (x : r=2) : n-l=4 ∧ n=12 ∧ n=3*4 := by
  unfold voices at *
  grind

end Talmud.FurnaceStanzas
