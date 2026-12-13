import VerifiedTalmud.Catalog

namespace Talmud.AlleyCap
open Catalog
set_option autoImplicit false

def many (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ (18≤n)

theorem boundary (n : Nat) : (many «shmuel-(amora)» n ∧ ¬(18<n)) ↔ n=18 := by
  unfold many at *
  grind

theorem sameTotal (n : Nat) (x : many «shmuel-(amora)» n) (y : ¬(18<n)) : min n 18=n ∧ min n 18=18 := by
  unfold many at *
  grind

end Talmud.AlleyCap
