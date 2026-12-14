import VerifiedTalmud.Catalog

namespace Talmud.CupUncertaintyDepth
open Catalog
set_option autoImplicit false

def consistent (p : Person) (n : Nat) (b : Prop) := p=«shmuel-(amora)» ∧ (0<n ∧ b)

theorem conflict (n : Nat) (b : Prop) (x : consistent «shmuel-(amora)» n b) (h : b ↔ n=1) : n=1 ∧ ¬consistent «shmuel-(amora)» (n+1) False := by
  unfold consistent at *
  grind

theorem persistence (n m : Nat) (b : Prop) (x : consistent «shmuel-(amora)» n b) : consistent «shmuel-(amora)» (n+m) b ∧ ¬consistent «shmuel-(amora)» (n+m) False := by
  unfold consistent at *
  grind

end Talmud.CupUncertaintyDepth
