import VerifiedTalmud.Catalog

namespace Talmud.ImperialMonths
open Catalog
set_option autoImplicit false

def arrival (p : Person) (s a : Nat) := p=«rav» ∧ (s+9≤a)

theorem delay (s a t : Nat) (h : arrival «rav» s a) (x : s≤t) (y : t<s+9) : t<a ∧ 9-(t-s)≤a-t := by
  unfold arrival at *
  grind

theorem rebase (s a b : Nat) (h : arrival «rav» s a) (x : s≤b) : arrival «rav» b a ↔ b-s≤a-(s+9) := by
  unfold arrival at *
  grind

end Talmud.ImperialMonths
