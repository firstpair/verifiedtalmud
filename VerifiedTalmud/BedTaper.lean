import VerifiedTalmud.Catalog

namespace Talmud.BedTaper
open Catalog
set_option autoImplicit false

def rows (p : Person) (a b r n : Nat) := p=«rabbi-yannai» ∧ (a=25 ∧ b=25 ∧ r≤a ∧ r+n=a+b)

theorem overlap (a b r n : Nat) (x : rows «rabbi-yannai» a b r n) : (n=50 ↔ r=0) ∧ 25≤n ∧ n≤50 := by
  unfold rows at *
  grind

theorem deficit (a b r n k : Nat) (x : rows «rabbi-yannai» a b r n) : (50≤n+k ↔ r≤k) ∧ (n=25 ↔ r=25) := by
  unfold rows at *
  grind

end Talmud.BedTaper
