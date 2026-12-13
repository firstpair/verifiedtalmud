import VerifiedTalmud.Catalog

namespace Talmud.OilScaling
open Catalog
set_option autoImplicit false

def oil (p : Person) (n r s : Nat) := p=«rava» ∧ (0<n ∧ r=n ∧ s=1)

theorem dispute (n r s : Nat) (h : oil «rava» n r s) : (r=s ↔ n=1) ∧ (n=60 → r-s=59) := by
  unfold oil at *
  grind

theorem split (n r s a b c : Nat) (x : oil «rava» n r s) (y : oil «rava» a b c) : oil «rava» (n+a) (r+b) s ∧ s+c>s := by
  unfold oil at *
  grind

end Talmud.OilScaling
