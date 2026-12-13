import VerifiedTalmud.Catalog

namespace Talmud.GraftCount
open Catalog
set_option autoImplicit false

def outside (p : Person) (d : Nat) := p=«shmuel-(amora)» ∧ 33<d

theorem shift (d n : Nat) (h : outside «shmuel-(amora)» d) : ¬outside «shmuel-(amora)» (d-n) ↔ d-33≤n := by
  unfold outside at *
  grind

theorem both (a b : Nat) (x : ¬outside «shmuel-(amora)» a) (y : outside «shmuel-(amora)» b) : a<b ∧ b-a=(b-33)+(33-a) := by
  unfold outside at *
  grind

end Talmud.GraftCount
