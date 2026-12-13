import VerifiedTalmud.Catalog

namespace Talmud.WornOrHeld
open Catalog
set_option autoImplicit false

def counted (p : Person) (t w : Nat) := p=«rava» ∧ w<t

theorem partition (t w a b : Nat) (x : w≤t) (y : b≤a) : counted «rava» (t+a) (w+b) ↔ counted «rava» t w ∨ counted «rava» a b := by
  unfold counted at *
  grind

theorem change (t w k : Nat) (x : w+k≤t) (h : counted «rava» t w) : ¬counted «rava» t (w+k) ↔ k=t-w := by
  unfold counted at *
  grind

end Talmud.WornOrHeld
