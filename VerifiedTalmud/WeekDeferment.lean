import VerifiedTalmud.Catalog

namespace Talmud.WeekDeferment
open Catalog
set_option autoImplicit false

def wait (p : Person) (a c : Nat) := p=«rava» ∧ (a+7≤c)

theorem week (a c : Nat) (x : a≤c) : wait «rava» a (c+7) ∧ (¬wait «rava» a c ↔ c-a<7) := by
  unfold wait at *
  grind

theorem common (a b c : Nat) (x : a≤b) : (wait «rava» a c ∧ wait «rava» b c) ↔ wait «rava» b c := by
  unfold wait at *
  grind

end Talmud.WeekDeferment
