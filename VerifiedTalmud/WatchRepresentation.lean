import VerifiedTalmud.Catalog

namespace Talmud.WatchRepresentation
open Catalog
set_option autoImplicit false

def rotation (c t n : Nat) := (t<24 ∧ n=24*c+t)

theorem unique (c t n d u : Nat) (x : rotation c t n) (y : rotation d u n) : c=d ∧ t=u := by
  unfold rotation at *
  grind

theorem advance (c t n : Nat) (x : rotation c t n) : rotation (c+1) t (n+24) ∧ ¬(rotation c t (n+24)) := by
  unfold rotation at *
  grind

end Talmud.WatchRepresentation
