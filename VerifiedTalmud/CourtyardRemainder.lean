import VerifiedTalmud.Catalog

namespace Talmud.CourtyardRemainder
open Catalog
set_option autoImplicit false

def layout (p : Person) (s n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ s+62+8+24+4+4+8+n=135

theorem balance (s n : Nat) (h : layout «rabbi-yehudah-b-ilai» s n) : s+n=25 ∧ s≤25 ∧ n≤25 := by
  unfold layout at *
  grind

theorem south (s n : Nat) (h : layout «rabbi-yehudah-b-ilai» s n) : 2*(s+30+16)<135 ↔ 4≤n := by
  unfold layout at *
  grind

end Talmud.CourtyardRemainder
