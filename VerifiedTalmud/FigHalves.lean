import VerifiedTalmud.Catalog

namespace Talmud.FigHalves
open Catalog
set_option autoImplicit false

def combine (p : Person) (a b u : Nat) (s : Prop) := p=«rava» ∧ a<u ∧ b<u ∧ s ∧ u≤a+b

theorem minimum (a b u : Nat) (x : combine «rava» a b u True) : 0<a ∧ 0<b ∧ a+b<2*u ∧ ¬combine «rava» a b u False := by
  unfold combine at *
  grind

theorem loss (a b u d : Nat) (h : combine «rava» a b u True) : combine «rava» (a-d) b u True ↔ d≤a+b-u := by
  unfold combine at *
  grind

end Talmud.FigHalves
