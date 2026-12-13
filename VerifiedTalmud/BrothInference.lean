import VerifiedTalmud.Catalog

namespace Talmud.BrothInference
open Catalog
set_option autoImplicit false

def broth (p : Person) (k n : Nat) := p=«rav» ∧ (1≤k ∧ k≤3 ∧ n=k+2)

theorem stages (k n : Nat) (x : broth «rav» k n) : 3≤n ∧ n≤5 ∧ (n=5 ↔ k=3) := by
  unfold broth at *
  grind

theorem limit (k n : Nat) (x : broth «rav» k n) : (n≤4 ↔ k≤2) ∧ ¬broth «rav» k (n+1) := by
  unfold broth at *
  grind

end Talmud.BrothInference
