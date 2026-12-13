import VerifiedTalmud.Catalog

namespace Talmud.LargeManeh
open Catalog
set_option autoImplicit false

def weight (p : Person) (m x : Nat) := p=«rav» ∧ (m=40 ∧ 2*x=3*m)

theorem sela (m x : Nat) (a : weight «rav» m x) : x=60 ∧ x-m=20 := by
  unfold weight at *
  grind

theorem unit (m x k : Nat) (h : weight «rav» m x) (y : 2*x=3*k) : k=m ∧ k≠25 := by
  unfold weight at *
  grind

end Talmud.LargeManeh
