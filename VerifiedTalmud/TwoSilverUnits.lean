import VerifiedTalmud.Catalog

namespace Talmud.TwoSilverUnits
open Catalog
set_option autoImplicit false

def silver (p : Person) (a b t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (2≤a ∧ 2≤b ∧ a+b=t)

theorem minimum (a b t : Nat) (x : silver «rabbi-yochanan-b-napacha» a b t) : 4≤t ∧ (t=4 ↔ a=2 ∧ b=2) := by
  unfold silver at *
  grind

theorem move (a b t k : Nat) (x : silver «rabbi-yochanan-b-napacha» a b t) : (silver «rabbi-yochanan-b-napacha» (a+k) (b-k) t ↔ k+2≤b) := by
  unfold silver at *
  grind

end Talmud.TwoSilverUnits
