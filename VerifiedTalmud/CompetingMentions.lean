import VerifiedTalmud.Catalog

namespace Talmud.CompetingMentions
open Catalog
set_option autoImplicit false

def space (p : Person) (a n : Nat) := p=«rava» ∧ 2+a+n≤3

theorem conflict (a n : Nat) (h : space «rava» a n) (x : 0<a) : n=0 ∧ a=1 := by
  unfold space at *
  grind

theorem shift (a n : Nat) (x : a=1) (y : n=1) : ¬space «rava» a n ∧ space «rava» a 0 ∧ space «rava» 0 n := by
  unfold space at *
  grind

end Talmud.CompetingMentions
