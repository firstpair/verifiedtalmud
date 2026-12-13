import VerifiedTalmud.Catalog

namespace Talmud.WildernessAge
open Catalog
set_option autoImplicit false

def intervals (p : Person) (a b c z : Nat) := p=«betzalel» ∧ (14≤z ∧ z+a+b+c+2=40)

theorem bound (a b c z : Nat) (x : intervals «betzalel» a b c z) : a≤8 ∨ b≤8 ∨ c≤8 := by
  unfold intervals at *
  grind

theorem equality (a b c z : Nat) (x : intervals «betzalel» a b c z) (h : 8≤a ∧ 8≤b ∧ 8≤c) : a=8 ∧ b=8 ∧ c=8 ∧ z=14 := by
  unfold intervals at *
  grind

end Talmud.WildernessAge
