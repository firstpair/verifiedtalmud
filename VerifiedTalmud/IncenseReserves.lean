import VerifiedTalmud.Catalog

namespace Talmud.IncenseReserves
open Catalog
set_option autoImplicit false

def supply (v m b h : Nat) := (v+m+2*b≤h)

theorem left (v m b h : Nat) (x : supply v m b h) : (supply v m (b+1) h ↔ 2≤h-(v+m+2*b)) := by
  unfold supply at *
  grind

theorem replacePairs (v m b h k : Nat) (t : k≤b) : (supply v m b h ↔ supply (v+2*k) m (b-k) h) := by
  unfold supply at *
  grind

end Talmud.IncenseReserves
