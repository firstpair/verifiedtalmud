import VerifiedTalmud.Catalog

namespace Talmud.NursingCount
open Catalog
set_option autoImplicit false

def lookback (p : Person) (t h : Nat) := p=«rabbi-meir» ∧ h=0 ∨ p=«rabbi-yehudah-b-ilai» ∧ h=min t 24

theorem matchTime (t h : Nat) : (lookback «rabbi-meir» t h ∧ lookback «rabbi-yehudah-b-ilai» t h) ↔ t=0 ∧ h=0 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold lookback at *
  grind

theorem extension (t h k : Nat) (x : lookback «rabbi-yehudah-b-ilai» t h) : (lookback «rabbi-yehudah-b-ilai» (t+k) h ↔ k=0 ∨ 24≤t) ∧ h≤24 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold lookback at *
  grind

end Talmud.NursingCount
