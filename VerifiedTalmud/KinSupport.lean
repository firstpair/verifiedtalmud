import VerifiedTalmud.Catalog

namespace Talmud.KinSupport
open Catalog
set_option autoImplicit false

def basis (p : Person) (s b : Prop) (n : Nat) := p=«shmuel-(amora)» ∧ ((s ∧ n=0) ∨ (¬s ∧ b ∧ n=1) ∨ (¬s ∧ ¬b ∧ n=2))

theorem unique (s b : Prop) (n m : Nat) (h : basis «shmuel-(amora)» s b n) (k : basis «shmuel-(amora)» s b m) : n=m ∧ n≤2 := by
  unfold basis at *
  grind

theorem priority (s b : Prop) (n : Nat) (h : basis «shmuel-(amora)» s b n) : (basis «shmuel-(amora)» s (¬b) n ↔ s) := by
  unfold basis at *
  grind

end Talmud.KinSupport
