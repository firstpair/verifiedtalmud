import VerifiedTalmud.Catalog

namespace Talmud.MismatchedIdentity
open Catalog
set_option autoImplicit false

def identity (p : Person) (i a : Nat) := p=«rabbi-natan-habavli» ∧ (i=a)

theorem separate (i j a : Nat) (x : i≠j) (y : identity «rabbi-natan-habavli» i a) : ¬ identity «rabbi-natan-habavli» j a ∧ j≠a := by
  unfold identity at *
  grind

theorem groupCase (i j : Nat) (x : i≠j) : (identity «rabbi-natan-habavli» i i ∨ identity «rabbi-natan-habavli» j i) ∧ ¬(identity «rabbi-natan-habavli» i i ∧ identity «rabbi-natan-habavli» j i) := by
  unfold identity at *
  grind

end Talmud.MismatchedIdentity
