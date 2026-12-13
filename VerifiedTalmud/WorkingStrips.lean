import VerifiedTalmud.Catalog

namespace Talmud.WorkingStrips
open Catalog
set_option autoImplicit false

def space (p : Person) (n w : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (n≤2 ∧ w=8+4*n)

theorem middle (n w : Nat) (x : space «rabbi-yishmael-b-elisha» n w) : (w=12 ↔ n=1) ∧ (w=8 ∨ w=12 ∨ w=16) := by
  unfold space at *
  grind

theorem reverse (n w : Nat) (x : space «rabbi-yishmael-b-elisha» n w) : space «rabbi-yishmael-b-elisha» (2-n) (24-w) ∧ w≤16 := by
  unfold space at *
  grind

end Talmud.WorkingStrips
