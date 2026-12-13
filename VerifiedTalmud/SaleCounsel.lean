import VerifiedTalmud.Catalog

namespace Talmud.SaleCounsel
open Catalog
set_option autoImplicit false

def sale (p : Person) (e s r : Nat) := p=«abaye» ∧ (s≤e ∧ r=e-s)

theorem loss (e s r : Nat) (x : sale «abaye» e s r) : r<e ↔ 0<s := by
  unfold sale at *
  grind

theorem contrast (e s r t : Nat) (x : sale «abaye» e s r) (y : sale «abaye» e t 0) : t-s=r := by
  unfold sale at *
  grind

end Talmud.SaleCounsel
