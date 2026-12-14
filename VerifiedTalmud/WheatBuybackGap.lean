import VerifiedTalmud.Catalog

namespace Talmud.WheatBuybackGap
open Catalog
set_option autoImplicit false

def proposal (p : Person) (d w n : Nat) := p=«rava» ∧ (d=30 ∧ w=25 ∧ n+w=d)

theorem difference (d w n : Nat) (x : proposal «rava» d w n) : 5*n=w ∧ 6*n=d := by
  unfold proposal at *
  grind

theorem offset (d w n k : Nat) (x : proposal «rava» d w n) : (w+k≤d ↔ k≤n) ∧ (w+k=d ↔ k=5) := by
  unfold proposal at *
  grind

end Talmud.WheatBuybackGap
