import VerifiedTalmud.Catalog

namespace Talmud.WaiverReceipt
open Catalog
set_option autoImplicit false

def due (p : Person) (n r c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (c=n-r)

theorem contrast (n r c : Nat) (x : r≤n) (h : due «rabbi-yehudah-b-ilai» n r c) : n-c=r ∧ (due «rabbi-yehudah-b-ilai» n 0 c ↔ r=0) := by
  unfold due at *
  grind

theorem identification (n r s c d : Nat) (h : r≤n) (k : s≤n) (x : due «rabbi-yehudah-b-ilai» n r c) (y : due «rabbi-yehudah-b-ilai» n s d) : c<d ↔ s<r := by
  unfold due at *
  grind

end Talmud.WaiverReceipt
