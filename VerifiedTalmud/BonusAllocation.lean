import VerifiedTalmud.Catalog

namespace Talmud.BonusAllocation
open Catalog
set_option autoImplicit false

def bonus (p : Person) (a b v : Nat) := p=«rabbi-yose-b-chalafta» ∧ (a=b ∧ a+b=v)

theorem even (a b v : Nat) (x : bonus «rabbi-yose-b-chalafta» a b v) : v=2*a ∧ v % 2=0 := by
  unfold bonus at *
  grind

theorem contrast (a b v : Nat) (x : bonus «rabbi-yose-b-chalafta» a b v) (y : v>0) : 0<a ∧ 0<b ∧ ¬bonus «rabbi-yose-b-chalafta» v 0 v := by
  unfold bonus at *
  grind

end Talmud.BonusAllocation
