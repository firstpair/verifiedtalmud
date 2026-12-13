import VerifiedTalmud.Catalog

namespace Talmud.SubjectExtent
open Catalog
set_option autoImplicit false

def mixed (n r : Nat) := (0<r ∧ r<n)

theorem retained (n r : Nat) (x : mixed n r) : 0<n-r ∧ n-r<n ∧ mixed n (n-r) := by
  unfold mixed at *
  grind

theorem step (n r : Nat) (h : mixed n r) : (¬mixed n (r+1) ↔ n-r=1) ∧ (¬mixed n (r-1) ↔ r=1) := by
  unfold mixed at *
  grind

end Talmud.SubjectExtent
