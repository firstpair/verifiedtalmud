import VerifiedTalmud.Catalog

namespace Talmud.RivalExclusion
open Catalog
set_option autoImplicit false

def sole (w e : Nat) := (e≤w ∧ w-e=1)

theorem counter (w : Nat) (x : w=2) : ¬sole w 0 ∧ sole w 1 := by
  unfold sole at *
  grind

theorem boundary (w e : Nat) (x : sole w e) (y : 1<w) : 0<e ∧ ¬sole w (e-1) := by
  unfold sole at *
  grind

end Talmud.RivalExclusion
