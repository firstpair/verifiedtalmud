import VerifiedTalmud.Catalog

namespace Talmud.VerandaDistance
open Catalog
set_option autoImplicit false

def permission (p : Person) (l d : Nat) := p=«rav» ∧ d≤l ∨ p=«shmuel-(amora)» ∧ d≤l ∧ d≤4

theorem different (l d : Nat) : (permission «rav» l d ∧ ¬ permission «shmuel-(amora)» l d) ↔ 4<d ∧ d≤l := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission at *
  grind

theorem allRoutes (l : Nat) : (∀ d, permission «rav» l d → permission «shmuel-(amora)» l d) ↔ l≤4 := by
  have x : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission
  constructor
  · intro h
    specialize h l
    grind
  · intro h d k
    grind

end Talmud.VerandaDistance
