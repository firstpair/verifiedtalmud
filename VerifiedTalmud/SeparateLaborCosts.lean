import VerifiedTalmud.Catalog

namespace Talmud.SeparateLaborCosts
open Catalog
set_option autoImplicit false

def cost (p : Person) (n u c : Nat) := p=«shmuel-(amora)» ∧ (n≤39 ∧ c=n*u)

theorem maximum (n u c : Nat) (x : cost «shmuel-(amora)» n u c) : c≤39*u ∧ (n≥2 → c≥2*u) := by
  have z := x.2.1
  have q := x.2.2
  rw [q]
  exact ⟨Nat.mul_le_mul_right u z, fun b => Nat.mul_le_mul_right u b⟩

theorem unit (n c : Nat) (x : cost «shmuel-(amora)» n 1 c) : c≤39 ∧ (c>1 ↔ n≥2) := by
  unfold cost at *
  grind

end Talmud.SeparateLaborCosts
