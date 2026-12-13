import VerifiedTalmud.Catalog

namespace Talmud.BoatConvention
open Catalog
set_option autoImplicit false

def capacity (p : Person) (a n : Nat) := p=«rav-pappa» ∧ n=30*a

theorem classes (x y : Nat) (x1 : capacity «rav-pappa» 1 x) (y1 : capacity «rav-pappa» 3 y) : x=30 ∧ y=3*x ∧ y-x=60 := by
  unfold capacity at *
  grind

theorem combine (a b x y : Nat) (h : capacity «rav-pappa» a x) (k : capacity «rav-pappa» b y) : capacity «rav-pappa» (a+b) (x+y) ∧ (x<y ↔ a<b) := by
  unfold capacity at *
  grind

end Talmud.BoatConvention
