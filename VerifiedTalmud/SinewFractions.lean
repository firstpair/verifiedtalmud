import VerifiedTalmud.Catalog

namespace Talmud.SinewFractions
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b c u v w : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (u<2*a ∧ v<2*b ∧ w<2*c ∧ a≤u ∧ b≤v ∧ c≤w)

theorem aggregate (a b c u v w : Nat) (x : majority «rav-yehudah-b-yechezkel» a b c u v w) : u+v+w+3≤2*(a+b+c) := by
  unfold majority at *
  grind

theorem converse (n : Nat) (h : 0<n) : ¬majority «rav-yehudah-b-yechezkel» n n 0 n n n ∧ 3*n<2*(n+n+0) := by
  unfold majority at *
  grind

end Talmud.SinewFractions
