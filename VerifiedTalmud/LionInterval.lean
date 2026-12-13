import VerifiedTalmud.Catalog

namespace Talmud.LionInterval
open Catalog
set_option autoImplicit false

def interval (p : Person) (a b : Nat) := p=«rav» ∧ (a+6≤b ∧ b≤a+12)

theorem combined (a b c : Nat) (x : interval «rav» a b) (y : interval «rav» b c) : 12≤c-a ∧ c-a≤24 := by
  unfold interval at *
  grind

theorem edge (a b c : Nat) (x : interval «rav» a b) (y : interval «rav» b c) (h : interval «rav» a c) : b=a+6 ∧ c=b+6 := by
  unfold interval at *
  grind

end Talmud.LionInterval
