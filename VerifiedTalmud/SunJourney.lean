import VerifiedTalmud.Catalog

namespace Talmud.SunJourney
open Catalog
set_option autoImplicit false

def travel (p : Person) (r s t k : Nat) := p=«rav» ∧ r<t ∧ t+k<s

theorem bound (r s t k : Nat) (x : travel «rav» r s t k) : k+2≤s-r ∧ (travel «rav» r s (r+1) k) := by
  unfold travel at *
  grind

theorem delay (r s t k n : Nat) (x : travel «rav» r s t k) : travel «rav» r s (t+n) k ↔ n<s-(t+k) := by
  unfold travel at *
  grind

end Talmud.SunJourney
