import VerifiedTalmud.Catalog

namespace Talmud.LapseDivision
open Catalog
set_option autoImplicit false

def offerings (p : Person) (l : Prop) (n : Nat) := p=«abaye» ∧ ((l ∧ n=1) ∨ (¬l ∧ n=2))

theorem discriminate (l : Prop) (n : Nat) (h : offerings «abaye» l n) : n>1 ↔ ¬l := by
  unfold offerings at *
  grind

theorem increment (n m : Nat) (h : offerings «abaye» True n) (k : offerings «abaye» False m) : m=n+1 ∧ m=2*n := by
  unfold offerings at *
  grind

end Talmud.LapseDivision
