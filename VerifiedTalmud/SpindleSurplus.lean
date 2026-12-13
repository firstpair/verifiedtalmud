import VerifiedTalmud.Catalog

namespace Talmud.SpindleSurplus
open Catalog
set_option autoImplicit false

def sacred (p : Person) (n q s : Nat) := p=«rabbi-meir» ∧ s=n-q ∨ p=«rabbi-yohanan-hasandlar» ∧ s=0

theorem agreement (n q s : Nat) : (sacred «rabbi-meir» n q s ∧ sacred «rabbi-yohanan-hasandlar» n q s) ↔ n≤q ∧ s=0 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» := by decide
  unfold sacred at *
  grind

theorem excess (n q s k : Nat) (x : sacred «rabbi-meir» n q s) (h : q≤n) : sacred «rabbi-meir» (n+k) q (s+k) ∧ (0<k → ¬sacred «rabbi-yohanan-hasandlar» (n+k) q (s+k)) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» := by decide
  unfold sacred at *
  grind

end Talmud.SpindleSurplus
