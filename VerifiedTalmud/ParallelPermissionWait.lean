import VerifiedTalmud.Catalog

namespace Talmud.ParallelPermissionWait
open Catalog
set_option autoImplicit false

def eligible (s t w : Nat) := (s≤t ∧ t≤w)

theorem earliest (s t w : Nat) (x : eligible s t w) : s≤w ∧ eligible s t t := by
  unfold eligible at *
  grind

theorem common (s t u v : Nat) (x : eligible s t u) (y : eligible s t v) : eligible s t (min u v) ∧ eligible s t (max u v) := by
  unfold eligible at *
  grind

end Talmud.ParallelPermissionWait
