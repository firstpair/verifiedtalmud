import VerifiedTalmud.Catalog

namespace Talmud.LoneStudy
open Catalog
set_option autoImplicit false

def fire (p : Person) (r : Prop) (n : Nat) := p=«rabbah-bar-bar-chanah» ∧ (1≤n ∧ (r → 2≤n))

theorem loss (n k : Nat) (x : fire «rabbah-bar-bar-chanah» True n) (y : n=k+1) : k>0 ∧ (¬fire «rabbah-bar-bar-chanah» True k ↔ k=1) := by
  unfold fire at *
  grind

theorem limits (n : Nat) (x : fire «rabbah-bar-bar-chanah» True n) : fire «rabbah-bar-bar-chanah» False n ∧ ¬fire «rabbah-bar-bar-chanah» True 1 := by
  unfold fire at *
  grind

end Talmud.LoneStudy
