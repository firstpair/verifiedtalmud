import VerifiedTalmud.Catalog

namespace Talmud.SimaiSequence
open Catalog
set_option autoImplicit false

def reaches (p : Person) (n : Nat) (s : Bool) := p=«rebbi-simai» ∧ (if s then 3≤n else 2≤n)

theorem only (n : Nat) : (reaches «rebbi-simai» n false ∧ ¬reaches «rebbi-simai» n true) ↔ n=2 := by
  unfold reaches at *
  grind

theorem prior (n : Nat) (h : reaches «rebbi-simai» n true) : reaches «rebbi-simai» (n-1) false ∧ reaches «rebbi-simai» n false := by
  unfold reaches at *
  grind

end Talmud.SimaiSequence
