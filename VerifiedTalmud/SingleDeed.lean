import VerifiedTalmud.Catalog

namespace Talmud.SingleDeed
open Catalog
set_option autoImplicit false

def prior (p : Person) (a b c : Nat) := p=«rav» ∧ (c>b+a)

theorem residual (a b c : Nat) : (prior «rav» a b c ↔ 0<c-a-b) := by
  unfold prior at *
  grind

theorem extra (a b c k : Nat) (x : prior «rav» a b c) : ¬ prior «rav» (a+k) b c ↔ c-a-b≤k := by
  unfold prior at *
  grind

end Talmud.SingleDeed
