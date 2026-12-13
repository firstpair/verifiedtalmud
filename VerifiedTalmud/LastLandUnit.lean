import VerifiedTalmud.Catalog

namespace Talmud.LastLandUnit
open Catalog
set_option autoImplicit false

def stands (p : Person) (t g : Nat) := p=«rav-nachman-b-yaakov» ∧ (g<t)

theorem critical (t g : Nat) (x : stands «rav-nachman-b-yaakov» t g) (h : ¬stands «rav-nachman-b-yaakov» t (g+1)) : t=g+1 := by
  unfold stands at *
  grind

theorem remainder (t a b : Nat) (h : a+b≤t) (x : stands «rav-nachman-b-yaakov» t a) (y : ¬stands «rav-nachman-b-yaakov» t (a+b)) : b=t-a ∧ 0<b := by
  unfold stands at *
  grind

end Talmud.LastLandUnit
