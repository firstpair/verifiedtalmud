import VerifiedTalmud.Catalog

namespace Talmud.CanopySpan
open Catalog
set_option autoImplicit false

def canopy (p : Person) (r w s d : Nat) := p=«rav-sheshet-b-rav-idi» ∧ (r<10 ∧ 30≤w ∧ s<10 ∧ d<10)

theorem edge (r w s d : Nat) (x : canopy «rav-sheshet-b-rav-idi» r w s d) : ¬canopy «rav-sheshet-b-rav-idi» (r+1) w (s+1) (d+1) ↔ r=9 ∨ s=9 ∨ d=9 := by
  unfold canopy at *
  grind

theorem approach (r w s d : Nat) (x : canopy «rav-sheshet-b-rav-idi» r w s d) : ¬canopy «rav-sheshet-b-rav-idi» r (w-1) s d ↔ w=30 := by
  unfold canopy at *
  grind

end Talmud.CanopySpan
