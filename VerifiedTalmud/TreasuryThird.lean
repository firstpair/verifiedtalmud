import VerifiedTalmud.Catalog

namespace Talmud.TreasuryThird
open Catalog
set_option autoImplicit false

def thirds (p : Person) (a t c n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (a=t ∧ t=c ∧ n=a+t+c)

theorem budget (a t c n : Nat) (h : thirds «rabbi-yehoshua-b-levi» a t c n) : n=3*t ∧ a+c=2*t := by
  unfold thirds at *
  grind

theorem expense (a t c n k : Nat) (h : thirds «rabbi-yehoshua-b-levi» a t c n) : (k≤t ↔ 3*k≤n) ∧ (t<k → n<3*k) := by
  unfold thirds at *
  grind

end Talmud.TreasuryThird
