import VerifiedTalmud.Catalog

namespace Talmud.EtrogDelay
open Catalog
set_option autoImplicit false

def fruit (p : Person) (d r s : Nat) := p=«rav» ∧ (1≤d ∧ d≤7 ∧ r=d ∧ s=d+1)

theorem interval (d r s : Nat) (x : fruit «rav» d r s) : s-r=1 ∧ (7<s ↔ d=7) := by
  unfold fruit at *
  grind

theorem overlap (d r s e a b : Nat) (x : fruit «rav» d r s) (y : fruit «rav» e a b) : (s=a ↔ e=d+1) ∧ (s<b ↔ r<a) := by
  unfold fruit at *
  grind

end Talmud.EtrogDelay
