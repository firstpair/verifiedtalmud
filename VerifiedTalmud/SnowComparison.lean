import VerifiedTalmud.Catalog

namespace Talmud.SnowComparison
open Catalog
set_option autoImplicit false

def weight (p : Person) (s r w : Nat) := p=«rava» ∧ w=5*s+r

theorem trade (s r w k n : Nat) (a : weight «rava» (s+k) r w) : weight «rava» s (r+n) w ↔ n=5*k := by
  unfold weight at *
  grind

theorem unique (s r w u v : Nat) (a : weight «rava» s r w) (b : weight «rava» u v w) (x : r<5) (y : v<5) : s=u ∧ r=v := by
  unfold weight at *
  grind

end Talmud.SnowComparison
