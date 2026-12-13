import VerifiedTalmud.Catalog

namespace Talmud.MerchantMargin
open Catalog
set_option autoImplicit false

def defect (p : Person) (a b : Nat) := p=«rava» ∧ (a≠b)

theorem below (a n : Nat) (h : 6<n) (x : a=n+1) : defect «rava» a n ∧ 6*(a-n)<n := by
  unfold defect at *
  grind

theorem margin (n k : Nat) (x : 0<k) : defect «rava» (n+k) n ∧ (n+k)-k=n := by
  unfold defect at *
  grind

end Talmud.MerchantMargin
