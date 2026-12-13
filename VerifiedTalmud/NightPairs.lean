import VerifiedTalmud.Catalog

namespace Talmud.NightPairs
open Catalog
set_option autoImplicit false

def cloths (n s h : Nat) := (0<n ∧ s=2*n ∧ h=2)

theorem extra (n s h : Nat) (x : cloths n s h) : s-h=2*(n-1) ∧ (s=h ↔ n=1) := by
  unfold cloths at *
  grind

theorem combine (n s h m u v : Nat) (x : cloths n s h) (y : cloths m u v) : cloths (n+m) (s+u) h ∧ ¬cloths (n+m) (s+u) (h+v) := by
  unfold cloths at *
  grind

end Talmud.NightPairs
