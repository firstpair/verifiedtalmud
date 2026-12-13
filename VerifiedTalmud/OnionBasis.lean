import VerifiedTalmud.Catalog

namespace Talmud.OnionBasis
open Catalog
set_option autoImplicit false

def basis (p : Person) (a g b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ g>a ∧ b=a+g

theorem extra (a g b : Nat) (x : basis «rabbi-yochanan-b-napacha» a g b) : b-g=a ∧ 2*a<b := by
  unfold basis at *
  grind

theorem partition (a g b c : Nat) (x : basis «rabbi-yochanan-b-napacha» a g b) : (b=g+c ↔ c=a) ∧ (b=g ↔ a=0) := by
  unfold basis at *
  grind

end Talmud.OnionBasis
