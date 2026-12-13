import VerifiedTalmud.Catalog

namespace Talmud.FestivalAdjacency
open Catalog
set_option autoImplicit false

def next (f o : Nat) := (o=f+1)

theorem lag (f o w : Nat) (h : next f o) (k : f<w) : (w=o ↔ w-f=1) ∧ (o<w ↔ 1<w-f) := by
  unfold next at *
  grind

theorem counts (f i j : Nat) (x : next f i) (y : next f j) : i=j ∧ i+49=f+50 := by
  unfold next at *
  grind

end Talmud.FestivalAdjacency
