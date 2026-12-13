import VerifiedTalmud.Catalog

namespace Talmud.BoardAccumulation
open Catalog
set_option autoImplicit false

def join (p : Person) (a b : Nat) := p=«shmuel-(amora)» ∧ (a+b≥24)

theorem threshold (a b : Nat) (x : join «shmuel-(amora)» a b) : 12≤a ∨ 12≤b := by
  unfold join at *
  grind

theorem narrow (a b : Nat) (x : join «shmuel-(amora)» a b) (h : a<4) : 20<b ∧ (join «shmuel-(amora)» a 20 ↔ False) := by
  unfold join at *
  grind

end Talmud.BoardAccumulation
