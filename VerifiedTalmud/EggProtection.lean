import VerifiedTalmud.Catalog

namespace Talmud.EggProtection
open Catalog
set_option autoImplicit false

def cover (p : Person) (c h : Nat) := p=«shmuel-(amora)» ∧ (h<c)

theorem contact (c h : Nat) (y : h=c) : ¬cover «shmuel-(amora)» c h ∧ cover «shmuel-(amora)» (c+1) h := by
  unfold cover at *
  grind

theorem lift (c h k : Nat) (x : ¬cover «shmuel-(amora)» c h) : cover «shmuel-(amora)» (c+k) h ↔ h-c<k := by
  unfold cover at *
  grind

end Talmud.EggProtection
