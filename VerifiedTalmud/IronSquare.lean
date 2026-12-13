import VerifiedTalmud.Catalog

namespace Talmud.IronSquare
open Catalog
set_option autoImplicit false

def fits (p : Person) (w h u : Nat) := p=«rav-yosef-b-chiyya» ∧ (u≤w ∧ u≤h)

theorem room (w h u : Nat) (x : fits «rav-yosef-b-chiyya» w h u) (y : ¬fits «rav-yosef-b-chiyya» w h (u+1)) : w=u ∨ h=u := by
  unfold fits at *
  grind

theorem thin (u : Nat) (h : 1<u) : ¬fits «rav-yosef-b-chiyya» (2*u) (u-1) u ∧ fits «rav-yosef-b-chiyya» u u u := by
  unfold fits at *
  grind

end Talmud.IronSquare
