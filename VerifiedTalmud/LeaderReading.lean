import VerifiedTalmud.Catalog

namespace Talmud.LeaderReading
open Catalog
set_option autoImplicit false

def leaders (p : Person) (t n : Nat) := p=«rabbi-abahu» ∧ (t=185000+n)

theorem bound (t n : Nat) (x : leaders «rabbi-abahu» t n) : (185000<t ↔ 0<n) ∧ t-n=185000 := by
  unfold leaders at *
  grind

theorem compatible (t n k : Nat) (h : leaders «rabbi-abahu» t n) : leaders «rabbi-abahu» (t+k) (n+k) ∧ (t+k=185000 ↔ n=0 ∧ k=0) := by
  unfold leaders at *
  grind

end Talmud.LeaderReading
