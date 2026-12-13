import VerifiedTalmud.Catalog

namespace Talmud.JointActors
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (a n : Nat) := p=«rabbi-yirmeyah» ∧ (a=2 ∧ n=1)

theorem counts (a n : Nat) (h : interpretation «rabbi-yirmeyah» a n) : a>n ∧ a=2*n := by
  unfold interpretation at *
  grind

theorem independence (a n : Nat) (h : interpretation «rabbi-yirmeyah» a n) : ¬(a>1 → n>1) ∧ ¬interpretation «rabbi-yirmeyah» a a := by
  unfold interpretation at *
  grind

end Talmud.JointActors
