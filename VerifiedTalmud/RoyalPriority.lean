import VerifiedTalmud.Catalog

namespace Talmud.RoyalPriority
open Catalog
set_option autoImplicit false

def precedence (p : Person) (k z n : Nat) := p=«zadok-the-priest» ∧ (k<z ∧ z<n)

theorem transitive (k z n : Nat) (x : precedence «zadok-the-priest» k z n) : k+2≤n ∧ ¬ precedence «zadok-the-priest» k n z := by
  unfold precedence at *
  grind

theorem compact (k z n : Nat) (x : precedence «zadok-the-priest» k z n) (h : n≤k+2) : z=k+1 ∧ n=z+1 := by
  unfold precedence at *
  grind

end Talmud.RoyalPriority
