import VerifiedTalmud.Catalog

namespace Talmud.MajorityLifetime
open Catalog
set_option autoImplicit false

def majority (p : Person) (n y : Nat) := p=«rabbi-chiyya» ∧ (n<2*y)

theorem strict (n : Nat) (h : n=70) : ¬ majority «rabbi-chiyya» n 35 ∧ majority «rabbi-chiyya» n 36 := by
  unfold majority at *
  grind

theorem first (n y : Nat) (x : majority «rabbi-chiyya» n (y+1)) (h : ¬ majority «rabbi-chiyya» n y) : n=2*y ∨ n=2*y+1 := by
  unfold majority at *
  grind

end Talmud.MajorityLifetime
