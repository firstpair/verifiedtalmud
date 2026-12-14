import VerifiedTalmud.Catalog

namespace Talmud.FourCupQuartarius
open Catalog
set_option autoImplicit false

def measure (p : Person) (q x y z w : Nat) := p=«rabbi-chiyya» ∧ (0<q ∧ x+y+z+w=q)

theorem share (q x y z w : Nat) (h : measure «rabbi-chiyya» q x y z w) (k : x=y) (l : y=z) (m : z=w) : 4*x=q ∧ x<q := by
  unfold measure at *
  grind

theorem offset (q x y z w : Nat) (h : measure «rabbi-chiyya» q x y z w) (k : 4*x>q) : 4*y<q ∨ 4*z<q ∨ 4*w<q := by
  unfold measure at *
  grind

end Talmud.FourCupQuartarius
