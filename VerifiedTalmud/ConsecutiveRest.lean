import VerifiedTalmud.Catalog

namespace Talmud.ConsecutiveRest
open Catalog
set_option autoImplicit false

def adjacent (p : Person) (s f : Nat) := p=«moses» ∧ (f=s+1)

theorem pair (s f : Nat) (x : adjacent «moses» s f) : f+1-s=2 ∧ ¬ adjacent «moses» f s := by
  unfold adjacent at *
  grind

theorem converse (s f : Nat)  : (f+1-s=2 ↔ adjacent «moses» s f) ∧ (s+1-f=2 → ¬adjacent «moses» s f) := by
  unfold adjacent at *
  grind

end Talmud.ConsecutiveRest
