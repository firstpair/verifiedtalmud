import VerifiedTalmud.Catalog

namespace Talmud.FinalDirection
open Catalog
set_option autoImplicit false

def defense (p : Person) (j t : Nat) := p=«rava» ∧ j<t

theorem delay (j t k : Nat) (a : defense «rava» j t) : defense «rava» (j+k) t ↔ k<t-j := by
  unfold defense at *
  grind

theorem cross (j t u : Nat) (a : ¬defense «rava» j t) (b : defense «rava» j u) : t≤j ∧ j<u ∧ t<u := by
  unfold defense at *
  grind

end Talmud.FinalDirection
