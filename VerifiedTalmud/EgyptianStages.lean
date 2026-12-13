import VerifiedTalmud.Catalog

namespace Talmud.EgyptianStages
open Catalog
set_option autoImplicit false

def generation (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ n=3 ∨ p=«rav-dimi» ∧ n=2

theorem step (a b : Nat) (x : generation «rabbi-yochanan-b-napacha» a) (y : generation «rav-dimi» b) : a=b+1 ∧ b<3 ∧ 3≤a := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi» := by decide
  unfold generation at *
  grind

theorem cutoff (a b t : Nat) (x : generation «rabbi-yochanan-b-napacha» a) (y : generation «rav-dimi» b) : (b<t ∧ t≤a) ↔ t=3 := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi» := by decide
  unfold generation at *
  grind

end Talmud.EgyptianStages
