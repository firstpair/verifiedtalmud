import VerifiedTalmud.Catalog

namespace Talmud.MidnightMargin
open Catalog
set_option autoImplicit false

def rise (p : Person) (n d x : Nat) := p=«king-david» ∧ (0<n ∧ 0<d ∧ x=6*n+3*d)

theorem balance (n d x : Nat) (h : rise «king-david» n d x) : 6*n<x ∧ (x=9*d ↔ n=d) := by
  unfold rise at *
  grind

theorem season (n d x a b y : Nat) (h : rise «king-david» n d x) (k : rise «king-david» a b y) (s : n+d=a+b) : (x<y ↔ n<a) ∧ (x=y ↔ n=a) := by
  unfold rise at *
  grind

end Talmud.MidnightMargin
