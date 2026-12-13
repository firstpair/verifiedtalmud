import VerifiedTalmud.Catalog

namespace Talmud.IntactMajority
open Catalog
set_option autoImplicit false

def permitted (p : Person) (l : Prop) (a b : Nat) := p=«shmuel-(amora)» ∧ (¬l ∨ b<a)

theorem split (a b : Nat) : (permitted «shmuel-(amora)» False a b ∧ ¬permitted «shmuel-(amora)» True a b) ↔ a≤b := by
  unfold permitted at *
  grind

theorem loss (a b : Nat) (h : permitted «shmuel-(amora)» True a b) : ¬permitted «shmuel-(amora)» True (a-1) (b+1) ↔ a≤b+2 := by
  unfold permitted at *
  grind

end Talmud.IntactMajority
