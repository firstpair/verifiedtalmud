import VerifiedTalmud.Catalog

namespace Talmud.DelayedTidings
open Catalog
set_option autoImplicit false

def period (p : Person) (d n : Nat) := p=«rabbi-akiva» ∧ (0<d ∧ (d≤30 ∧ n=7 ∨ d>30 ∧ n=1))

theorem transition (d n m : Nat) (x : period «rabbi-akiva» d n) (y : period «rabbi-akiva» (d+1) m) : (m<n ↔ d=30) ∧ (m≠n → n=m+6) := by
  unfold period at *
  grind

theorem delay (d k n : Nat) (x : period «rabbi-akiva» d n) : (¬period «rabbi-akiva» (d+k) n ↔ d≤30 ∧ 30<d+k) := by
  unfold period at *
  grind

end Talmud.DelayedTidings
