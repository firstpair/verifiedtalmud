import VerifiedTalmud.Catalog

namespace Talmud.OliveRemnant
open Catalog
set_option autoImplicit false

def retention (p : Person) (n k : Nat) := p=«rabbi-yonah» ∧ (n=340*k)

theorem loss (n k : Nat) (x : retention «rabbi-yonah» n k) : n-k=339*k ∧ (n-k>k ↔ 0<n) := by
  unfold retention at *
  grind

theorem difference (n k m j : Nat) (x : retention «rabbi-yonah» n k) (y : retention «rabbi-yonah» m j) (h : n<m) : k<j ∧ n+340≤m ∧ n-k+339≤m-j := by
  unfold retention at *
  grind

end Talmud.OliveRemnant
