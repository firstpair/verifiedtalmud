import VerifiedTalmud.Catalog

namespace Talmud.RiverExposure
open Catalog
set_option autoImplicit false

def impure (p : Person) (w c : Nat) := p=«rabbi-yose-hagelili» ∧ (w<c)

theorem order (w c : Nat) (h : impure «rabbi-yose-hagelili» w c) : ¬impure «rabbi-yose-hagelili» c w ∧ ¬impure «rabbi-yose-hagelili» c c := by
  unfold impure at *
  grind

theorem delay (w c k : Nat) (x : impure «rabbi-yose-hagelili» w c) : (¬impure «rabbi-yose-hagelili» (w+k) c ↔ c-w≤k) := by
  unfold impure at *
  grind

end Talmud.RiverExposure
