import VerifiedTalmud.Catalog

namespace Talmud.MinimalPyres
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b x y : Nat) := p=«rav-chiya-b-ashi» ∧ (x≤a ∧ y≤b ∧ a<2*x ∧ b<2*y)

theorem pooled (a b x y : Nat) (h : majority «rav-chiya-b-ashi» a b x y) : a+b<2*(x+y) ∧ x+y≥2 := by
  unfold majority at *
  grind

theorem loss (n : Nat) (h : n>0) : 3*n<2*(2*n+0) ∧ ¬majority «rav-chiya-b-ashi» (2*n) n (2*n) 0 := by
  unfold majority at *
  grind

end Talmud.MinimalPyres
