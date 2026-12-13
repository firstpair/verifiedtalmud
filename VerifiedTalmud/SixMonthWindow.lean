import VerifiedTalmud.Catalog

namespace Talmud.SixMonthWindow
open Catalog
set_option autoImplicit false

def window (p : Person) (s m : Nat) := p=«rebbi-sabbatai» ∧ s≤m ∧ m<s+6

theorem distance (s m n : Nat) (x : window «rebbi-sabbatai» s m) (y : window «rebbi-sabbatai» s n) : m-n≤5 ∧ n-m≤5 := by
  unfold window at *
  grind

theorem exit (s m k : Nat) (x : window «rebbi-sabbatai» s m) : ¬window «rebbi-sabbatai» s (m+k) ↔ s+6-m≤k := by
  unfold window at *
  grind

end Talmud.SixMonthWindow
