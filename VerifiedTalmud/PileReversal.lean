import VerifiedTalmud.Catalog

namespace Talmud.PileReversal
open Catalog
set_option autoImplicit false

def suspect (p : Person) (n s : Nat) := p=«rabbi-meir» ∧ (1≤n ∧ n≤3 ∧ ((n<3 ∧ s+n=3) ∨ (n=3 ∧ s=3)))

theorem reversal (n s r : Nat) (x : suspect «rabbi-meir» n s) (y : suspect «rabbi-meir» (n+1) r) : (r>s ↔ n=2) ∧ (r≤s → s=r+1) := by
  unfold suspect at *
  grind

theorem inverse (n s : Nat) (x : suspect «rabbi-meir» n s) : (s=1 ↔ n=2) ∧ (s=n ↔ n=3) ∧ s>0 := by
  unfold suspect at *
  grind

end Talmud.PileReversal
