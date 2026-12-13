import VerifiedTalmud.Catalog

namespace Talmud.ElevatedHouses
open Catalog
set_option autoImplicit false

def clear (p : Person) (a b : Nat) := p=«rav» ∧ (a=b)

theorem shift (a b k : Nat) : clear «rav» (a+k) (b+k) ↔ clear «rav» a b := by
  unfold clear at *
  grind

theorem correction (a b k : Nat) (x : clear «rav» (a+k) b) : a≤b ∧ k=b-a := by
  unfold clear at *
  grind

end Talmud.ElevatedHouses
