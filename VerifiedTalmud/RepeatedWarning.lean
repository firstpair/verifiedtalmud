import VerifiedTalmud.Catalog

namespace Talmud.RepeatedWarning
open Catalog
set_option autoImplicit false

def units (w n : Nat) := (n=w+1)

theorem extra (w n k : Nat) (x : units w n) : units (w+k) (n+k) ∧ (units (w+k) n ↔ k=0) := by
  unfold units at *
  grind

theorem combine (w n v m : Nat) (x : units w n) (y : units v m) : units (w+v) (n+m-1) ∧ ¬units (w+v) (n+m) := by
  unfold units at *
  grind

end Talmud.RepeatedWarning
