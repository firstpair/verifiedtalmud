import VerifiedTalmud.Catalog

namespace Talmud.BedCordReadings
open Catalog
set_option autoImplicit false

def levels (p : Person) (m t : Nat) := p=«rav-dimi» ∧ ((m=2 ∧ t=1) ∨ (m=1 ∧ t=0))

theorem difference (m t : Nat) (h : levels «rav-dimi» m t) : m=t+1 ∧ m≤2 := by
  unfold levels at *
  grind

theorem shared (m t : Nat) (h : levels «rav-dimi» m t) : (t=1 ↔ m=2) ∧ (m=1 ↔ t=0) := by
  unfold levels at *
  grind

end Talmud.BedCordReadings
