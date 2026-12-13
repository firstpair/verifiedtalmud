import VerifiedTalmud.Catalog

namespace Talmud.GraftedCitron
open Catalog
set_option autoImplicit false

def forbidden (p : Person) (o g t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<o ∧ t=o+g)

theorem majority (o g t : Nat) (h : forbidden «rabbi-yochanan-b-napacha» o g t) (x : o<g) : 2*o<t ∧ t-g=o := by
  unfold forbidden at *
  grind

theorem stability (o g t k : Nat) (h : forbidden «rabbi-yochanan-b-napacha» o g t) : forbidden «rabbi-yochanan-b-napacha» o (g+k) (t+k) ∧ o≤t+k := by
  unfold forbidden at *
  grind

end Talmud.GraftedCitron
