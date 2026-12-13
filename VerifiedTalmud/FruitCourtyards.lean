import VerifiedTalmud.Catalog

namespace Talmud.FruitCourtyards
open Catalog
set_option autoImplicit false

def returnTo (p : Person) (o d : Nat) := p=«rav-nachman-b-yaakov» ∧ (o=d)

theorem unique (o b c : Nat) (x : returnTo «rav-nachman-b-yaakov» o b) (y : returnTo «rav-nachman-b-yaakov» o c) : b=c := by
  unfold returnTo at *
  grind

theorem reversal (o b c : Nat) (h : b≠c) (x : returnTo «rav-nachman-b-yaakov» o b) : ¬returnTo «rav-nachman-b-yaakov» o c ∧ returnTo «rav-nachman-b-yaakov» c c ∧ ¬returnTo «rav-nachman-b-yaakov» c b := by
  unfold returnTo at *
  grind

end Talmud.FruitCourtyards
