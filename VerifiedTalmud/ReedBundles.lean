import VerifiedTalmud.Catalog

namespace Talmud.ReedBundles
open Catalog
set_option autoImplicit false

def comparison (p : Person) (s l a b : Nat) := p=«rav-chisda» ∧ (s<l ∧ a=b)

theorem dominance (s l a b x y : Nat) (h : comparison «rav-chisda» s l a b) : s+x<l+x ∧ a+y=b+y := by
  unfold comparison at *
  grind

theorem target (s l a b t : Nat) (h : comparison «rav-chisda» s l a b) (k : s<t) (u : t≤l) : 0<t-s ∧ t-l=0 ∧ b≤a := by
  unfold comparison at *
  grind

end Talmud.ReedBundles
