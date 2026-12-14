import VerifiedTalmud.Catalog

namespace Talmud.CloakSharing
open Catalog
set_option autoImplicit false

def capacity (p : Person) (n s : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (n≤6*s)

theorem least (n s : Nat) (x : capacity «rabbi-yehudah-b-ilai» n (s+1)) : (¬capacity «rabbi-yehudah-b-ilai» n s ↔ 6*s<n ∧ n≤6*s+6) := by
  unfold capacity at *
  grind

theorem join (a b c d : Nat) (x : capacity «rabbi-yehudah-b-ilai» a b) (y : capacity «rabbi-yehudah-b-ilai» c d) : capacity «rabbi-yehudah-b-ilai» (a+c) (b+d) ∧ (capacity «rabbi-yehudah-b-ilai» (a+c) b ↔ c≤6*b-a) := by
  unfold capacity at *
  grind

end Talmud.CloakSharing
