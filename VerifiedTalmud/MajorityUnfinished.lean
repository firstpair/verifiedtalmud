import VerifiedTalmud.Catalog

namespace Talmud.MajorityUnfinished
open Catalog
set_option autoImplicit false

def majority (n t : Nat) := (t≤n ∧ n<t+t)

theorem unique (n t : Nat) (x : majority n t) : ¬(majority n (n-t)) ∧ n-t<t := by
  unfold majority at *
  grind

theorem minimal (n t : Nat) (x : majority n t) : ¬(majority n (t-1)) ↔ (t+t=n+1 ∨ t+t=n+2) := by
  unfold majority at *
  grind

end Talmud.MajorityUnfinished
