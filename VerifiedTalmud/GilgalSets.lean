import VerifiedTalmud.Catalog

namespace Talmud.GilgalSets
open Catalog
set_option autoImplicit false

def stones (p : Person) (j g m : Nat) := p=«joshua» ∧ (j=12 ∧ g=12 ∧ 0<m)

theorem total (j g m : Nat) (x : stones «joshua» j g m) : 24<j+g+m ∧ j+g+m-24=m := by
  unfold stones at *
  grind

theorem unknown (j g m : Nat) (x : stones «joshua» j g m) : stones «joshua» j g (m+1) ∧ (j+g+m=36 ↔ m=12) := by
  unfold stones at *
  grind

end Talmud.GilgalSets
