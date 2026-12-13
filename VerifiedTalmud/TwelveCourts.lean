import VerifiedTalmud.Catalog

namespace Talmud.TwelveCourts
open Catalog
set_option autoImplicit false

def seat (p : Person) (n k : Nat) := p=«rabbi-nehemiyah» ∧ (23+k≤n)

theorem fit (n k : Nat) (x : seat «rabbi-nehemiyah» n k) : (seat «rabbi-nehemiyah» n (k+1) ↔ 23+k<n) ∧ 23≤n-k := by
  unfold seat at *
  grind

theorem twelve (n k : Nat) (x : seat «rabbi-nehemiyah» n k) (q : n<12*23) : k<253 ∧ ¬seat «rabbi-nehemiyah» n 253 := by
  unfold seat at *
  grind

end Talmud.TwelveCourts
