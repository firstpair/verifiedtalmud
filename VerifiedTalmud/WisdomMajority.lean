import VerifiedTalmud.Catalog

namespace Talmud.WisdomMajority
open Catalog
set_option autoImplicit false

def teacher (p : Person) (a n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤n ∧ n<2*a)

theorem unique (a b n : Nat) (h : teacher «rabbi-yochanan-b-napacha» a n) (k : teacher «rabbi-yochanan-b-napacha» b n) : n<a+b ∧ ¬(a+b≤n) := by
  unfold teacher at *
  grind

theorem dilution (a n d : Nat) (h : teacher «rabbi-yochanan-b-napacha» a n) : ¬teacher «rabbi-yochanan-b-napacha» a (n+d) ↔ 2*a-n≤d := by
  unfold teacher at *
  grind

end Talmud.WisdomMajority
