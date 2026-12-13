import VerifiedTalmud.Catalog

namespace Talmud.SixClauses
open Catalog
set_option autoImplicit false

def included (p : Person) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (6<n ∧ n≤15)

theorem count (n : Nat) (x : included «rav-yehudah-b-yechezkel» n) : 1≤n-6 ∧ n-6≤9 := by
  unfold included at *
  grind

theorem inverse (k : Nat) : included «rav-yehudah-b-yechezkel» (6+k) ↔ 1≤k ∧ k≤9 := by
  unfold included at *
  grind

end Talmud.SixClauses
