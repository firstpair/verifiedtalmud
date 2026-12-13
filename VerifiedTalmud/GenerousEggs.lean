import VerifiedTalmud.Catalog

namespace Talmud.GenerousEggs
open Catalog
set_option autoImplicit false

def measure (p : Person) (e m : Nat) := p=«rabbi-yohanan-b-berokah» ∧ (2*m=3*e)

theorem size (e m f n : Nat) (x : measure «rabbi-yohanan-b-berokah» e m) (y : measure «rabbi-yohanan-b-berokah» f n) : (e<f ↔ m<n) ∧ (e=f ↔ m=n) := by
  unfold measure at *
  grind

theorem difference (e m f n : Nat) (x : measure «rabbi-yohanan-b-berokah» e m) (y : measure «rabbi-yohanan-b-berokah» f n) (a : e≤f) : 2*(n-m)=3*(f-e) := by
  unfold measure at *
  grind

end Talmud.GenerousEggs
