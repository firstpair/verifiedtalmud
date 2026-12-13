import VerifiedTalmud.Catalog

namespace Talmud.BorrowerTiming
open Catalog
set_option autoImplicit false

def release (r j e : Nat) := (j<e ∧ r<e)

theorem extension (r j e : Nat) (x : release r j e) : ¬r<j ↔ j≤r ∧ r<e := by
  unfold release at *
  grind

theorem window (j e : Nat) : (∃ r, j<r ∧ release r j e) ↔ j+1<e := by
  unfold release at *
  grind

end Talmud.BorrowerTiming
