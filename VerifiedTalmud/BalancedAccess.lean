import VerifiedTalmud.Catalog

namespace Talmud.BalancedAccess
open Catalog
set_option autoImplicit false

def upper (p : Person) (d u : Nat) := p=«shmuel-(amora)» ∧ (10<d ∧ u<3)

theorem separation (d u : Nat) (h : upper «shmuel-(amora)» d u) : d≥u+9 ∧ ¬upper «shmuel-(amora)» u d := by
  unfold upper at *
  grind

theorem perturb (d u : Nat) (h : upper «shmuel-(amora)» d u) : ¬upper «shmuel-(amora)» (d-1) (u+1) ↔ d=11 ∨ u=2 := by
  unfold upper at *
  grind

end Talmud.BalancedAccess
