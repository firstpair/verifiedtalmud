import VerifiedTalmud.Catalog

namespace Talmud.RepeatedGrounds
open Catalog
set_option autoImplicit false

def counts (p : Person) (n : Nat) := p=«sumkhos» ∧ n=2 ∨ p=«rabbi-yohanan-b-nuri» ∧ n=3

theorem compare (n m : Nat) (a : counts «sumkhos» n) (b : counts «rabbi-yohanan-b-nuri» m) : 1<n ∧ n<m ∧ m-1=n := by
  have distinct : «sumkhos» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold counts at *
  grind

theorem compression (n m : Nat) (a : counts «sumkhos» n) (b : counts «rabbi-yohanan-b-nuri» m) : n+m-2=3 ∧ n-1<m-1 := by
  have distinct : «sumkhos» ≠ «rabbi-yohanan-b-nuri» := by decide
  unfold counts at *
  grind

end Talmud.RepeatedGrounds
