import VerifiedTalmud.Catalog

namespace Talmud.EighthDayShave
open Catalog
set_option autoImplicit false

/- Day seven is the completion day for the stated schedule.
   The comparator requires passage through sunset after shaving. -/
def earliest (p : Person) (shave : Nat) :=
  if p = «rabbi-akiva» then max 8 shave else shave+1

theorem same (s : Nat) (h : 7≤s) :
    earliest «rabbi-akiva» s = s+1 ↔ s = 7 := by
  simp [earliest]
  omega

theorem delay (s : Nat) (h : 7≤s) :
    earliest «rabbi-akiva» (s+1) - earliest «rabbi-akiva» s = if s=7 then 0 else 1 := by
  simp [earliest]
  split <;> omega

end Talmud.EighthDayShave
