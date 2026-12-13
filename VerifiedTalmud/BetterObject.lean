import VerifiedTalmud.Catalog

namespace Talmud.BetterObject
open Catalog
set_option autoImplicit false

def upgrade (p : Person) (a b : Nat) := p=«rav-huna» ∧ (a≤b ∧ 3*(b-a)≤a)

theorem price (a b : Nat) (x : a≤b) : upgrade «rav-huna» a b ↔ 3*b≤4*a := by
  unfold upgrade at *
  grind

theorem next (a b : Nat) (x : upgrade «rav-huna» a b) : ¬upgrade «rav-huna» a (b+1) ↔ 4*a<3*b+3 := by
  unfold upgrade at *
  grind

end Talmud.BetterObject
