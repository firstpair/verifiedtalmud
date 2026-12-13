import VerifiedTalmud.Catalog

namespace Talmud.FenugreekBeds
open Catalog
set_option autoImplicit false

def stock (p : Person) (b r n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ r<4 ∧ n=25*(4*b+r)

theorem unique (b r n x y : Nat) (h : stock «rabbi-yochanan-b-napacha» b r n) (k : stock «rabbi-yochanan-b-napacha» x y n) : b=x ∧ r=y := by
  unfold stock at *
  grind

theorem next (b r n : Nat) (h : stock «rabbi-yochanan-b-napacha» b r n) : stock «rabbi-yochanan-b-napacha» (b+1) 0 (n+25) ↔ r=3 := by
  unfold stock at *
  grind

end Talmud.FenugreekBeds
