import VerifiedTalmud.Catalog

namespace Talmud.SecondAward
open Catalog
set_option autoImplicit false

def award (p : Person) (_a b x : Nat) := p=«rebbi-nasa» ∧ x=b

theorem swap (a b x : Nat) (h : award «rebbi-nasa» a b x) : award «rebbi-nasa» b a x ↔ a=b := by
  unfold award at *
  grind

theorem difference (a b x y : Nat) (h : award «rebbi-nasa» a b x) (k : award «rebbi-nasa» b a y) : x+y=a+b ∧ (x<y ↔ b<a) := by
  unfold award at *
  grind

end Talmud.SecondAward
