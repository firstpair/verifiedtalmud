import VerifiedTalmud.Catalog

namespace Talmud.PotterPermission
open Catalog
set_option autoImplicit false

def allocation (o c d : Prop) := (¬c ∧ (d ↔ o))

theorem external (o c d : Prop) (x : allocation o c d) : (¬c ∧ ¬d ↔ ¬o) := by
  unfold allocation at *
  grind

theorem contrast (c d : Prop) (x : allocation True c d) : allocation False c (¬d) ∧ ¬allocation False c d := by
  unfold allocation at *
  grind

end Talmud.PotterPermission
