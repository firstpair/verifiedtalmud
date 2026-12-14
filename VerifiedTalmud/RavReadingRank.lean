import VerifiedTalmud.Catalog

namespace Talmud.RavReadingRank
open Catalog
set_option autoImplicit false

def reading (p : Person) (r n : Nat) := p=«rav» ∧ ((r=1 ∨ r=3) ∧ r<n)

theorem fourth (r n : Nat) (x : reading «rav» r n) (h : n≤3) : r=1 ∧ 2≤n := by
  unfold reading at *
  grind

theorem test (n : Nat) : (reading «rav» 1 n ∧ ¬(reading «rav» 3 n)) ↔ 2≤n ∧ n≤3 := by
  unfold reading at *
  grind

end Talmud.RavReadingRank
