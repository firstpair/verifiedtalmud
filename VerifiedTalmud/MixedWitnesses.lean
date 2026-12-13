import VerifiedTalmud.Catalog

namespace Talmud.MixedWitnesses
open Catalog
set_option autoImplicit false

def join (p : Person) (w j : Nat) := p=«shmuel-(amora)» ∧ (2≤w+j)

theorem mixed (w j : Nat) (x : join «shmuel-(amora)» w j) (a : w<2) (b : j<2) : w=1 ∧ j=1 := by
  unfold join at *
  grind

theorem loss (w j : Nat) (x : join «shmuel-(amora)» w j) : (¬ join «shmuel-(amora)» (w-1) j ∧ ¬ join «shmuel-(amora)» w (j-1)) ↔ w=1 ∧ j=1 := by
  unfold join at *
  grind

end Talmud.MixedWitnesses
