import VerifiedTalmud.Catalog

namespace Talmud.PassoverTie
open Catalog
set_option autoImplicit false

def comparison (p : Person) (i t : Nat) := p=«rav» ∧ (i≤t ∧ 0<t ∧ t≤2*i)

theorem difference (i t : Nat) (x : comparison «rav» i t) : (¬(t<2*i) ↔ i=t-i) := by
  unfold comparison at *
  grind

theorem odd (i n : Nat) (h : comparison «rav» i (2*n+1)) : n<i ∧ ¬comparison «rav» (2*n+1-i) (2*n+1) := by
  unfold comparison at *
  grind

end Talmud.PassoverTie
