import VerifiedTalmud.Catalog

namespace Talmud.DistinctionTotals
open Catalog
set_option autoImplicit false

def total (p : Person) (a b c : Nat) := p=«rabbi-menachem-b-simai» ∧ (c=a+3*b)

theorem difference (a b c : Nat) (x : total «rabbi-menachem-b-simai» a b c) : c-(a+b)=2*b ∧ a+b≤c := by
  unfold total at *
  grind

theorem recover (a b c d e : Nat) (x : total «rabbi-menachem-b-simai» a b c) (y : total «rabbi-menachem-b-simai» d e c) (z : a+b=d+e) : a=d ∧ b=e := by
  unfold total at *
  grind

end Talmud.DistinctionTotals
