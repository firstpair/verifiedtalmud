import VerifiedTalmud.Catalog

namespace Talmud.PerutaTransfer
open Catalog
set_option autoImplicit false

def below (p : Person) (d g : Nat) := p=«rava» ∧ (0<g ∧ d<g)

theorem rise (d g k : Nat) (h : below «rava» d g) : (¬below «rava» (d+k) g ↔ g-d≤k) := by
  unfold below at *
  grind

theorem last (d g : Nat) (x : below «rava» d g) (y : ¬below «rava» (d+1) g) : d+1=g ∧ d<g := by
  unfold below at *
  grind

end Talmud.PerutaTransfer
