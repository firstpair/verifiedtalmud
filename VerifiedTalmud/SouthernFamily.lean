import VerifiedTalmud.Catalog

namespace Talmud.SouthernFamily
open Catalog
set_option autoImplicit false

def report (p : Person) (a c : Nat) := p=«rabbi-yaakov-b-idi» ∧ (a<c)

theorem margin (a c : Nat) (x : report «rabbi-yaakov-b-idi» a c) : 0<c-a ∧ a+1≤c := by
  unfold report at *
  grind

theorem sensitivity (a c k : Nat) (x : report «rabbi-yaakov-b-idi» a c) : report «rabbi-yaakov-b-idi» (a+k) c ↔ k<c-a := by
  unfold report at *
  grind

end Talmud.SouthernFamily
