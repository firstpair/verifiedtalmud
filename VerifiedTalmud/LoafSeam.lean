import VerifiedTalmud.Catalog

namespace Talmud.LoafSeam
open Catalog
set_option autoImplicit false

def intact (p : Person) (n j : Nat) := p=«rav-chisda» ∧ 0<n ∧ j=0

theorem batch (n j m k : Nat) (x : 0<n) (y : 0<m) : intact «rav-chisda» (n+m) (j+k) ↔ intact «rav-chisda» n j ∧ intact «rav-chisda» m k := by
  unfold intact at *
  grind

theorem repair (n j k : Nat) (x : 0<n) (y : k≤j) : intact «rav-chisda» n (j-k) ↔ k=j := by
  unfold intact at *
  grind

end Talmud.LoafSeam
