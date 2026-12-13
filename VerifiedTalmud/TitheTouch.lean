import VerifiedTalmud.Catalog

namespace Talmud.TitheTouch
open Catalog
set_option autoImplicit false

def contact (p : Person) (d h : Nat) := p=«rabbi-meir» ∧ (d=1 ∧ h=2)

theorem sequence (d h : Nat) (x : contact «rabbi-meir» d h) : h=d+1 ∧ d<h ∧ h-d=1 := by
  unfold contact at *
  grind

theorem cutoff (d h k : Nat) (x : contact «rabbi-meir» d h) : (d≤k ∧ ¬h≤k) ↔ k=1 := by
  unfold contact at *
  grind

end Talmud.TitheTouch
