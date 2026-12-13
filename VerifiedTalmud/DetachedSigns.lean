import VerifiedTalmud.Catalog

namespace Talmud.DetachedSigns
open Catalog
set_option autoImplicit false

def majority (p : Person) (d r : Nat) := p=«shmuel-(amora)» ∧ (r<d)

theorem repair (d r : Nat) (x : majority «shmuel-(amora)» d r) (k : Nat) (y : k≤d) : (majority «shmuel-(amora)» (d-k) (r+k) ↔ r+k+k<d) ∧ 0<d := by
  unfold majority at *
  grind

theorem boundary (d r : Nat) (x : majority «shmuel-(amora)» d r) (y : ¬majority «shmuel-(amora)» (d-1) (r+1)) : d=r+1 ∨ d=r+2 := by
  unfold majority at *
  grind

end Talmud.DetachedSigns
