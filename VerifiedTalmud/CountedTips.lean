import VerifiedTalmud.Catalog

namespace Talmud.CountedTips
open Catalog
set_option autoImplicit false

def maleList (p : Person) (b m : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (b=20+2+1+1 ∧ m=b+2)

theorem reconcile (b m : Nat) (x : maleList «rabbi-yehudah-b-ilai» b m) : b=24 ∧ m=26 := by
  unfold maleList at *
  grind

theorem difference (b m : Nat) (x : maleList «rabbi-yehudah-b-ilai» b m) (k : Nat) : m=20+k ↔ k=6 := by
  unfold maleList at *
  grind

end Talmud.CountedTips
