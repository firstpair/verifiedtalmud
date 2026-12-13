import VerifiedTalmud.Catalog
/-! 4a:10. One divine master is fixed. Additional masters are counted separately. Only this qualification is examined. -/
namespace Talmud.AppearanceMasters
open Catalog

def qualifies (p : Person) (other : Nat) := p = «rav-huna» ∧ 1 + other = 1
theorem none (n : Nat) : qualifies «rav-huna» n ↔ n = 0 := by simp [qualifies]
theorem removal (n k : Nat) (h : k ≤ n) : qualifies «rav-huna» (n-k) ↔ k = n := by rw [none]; omega

end Talmud.AppearanceMasters
