import VerifiedTalmud.Catalog

namespace Talmud.ShemaRecovery
open Catalog
set_option autoImplicit false

def blessings (m e b a : Nat) := (b=2*(m+e) ∧ a=m+2*e)

theorem recover (m e b a : Nat) (x : blessings m e b a) : e=a-b/2 ∧ m=b-a := by
  unfold blessings at *
  grind

theorem bounds (m e b a : Nat) (x : blessings m e b a) : b≤2*a ∧ a≤b ∧ (b=a ↔ m=0) := by
  unfold blessings at *
  grind

end Talmud.ShemaRecovery
