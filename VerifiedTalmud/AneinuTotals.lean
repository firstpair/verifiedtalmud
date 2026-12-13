import VerifiedTalmud.Catalog

namespace Talmud.AneinuTotals
open Catalog
set_option autoImplicit false

def total (p : Person) (individual earlyLeaders : Nat) :=
  if p = «rav-sheshet» then 18*individual + 19*earlyLeaders else 19*(individual+earlyLeaders)

theorem gap (i l : Nat) :
    total «rav-yehudah-b-yechezkel» i l - total «rav-sheshet» i l = i := by
  simp [total,show «rav-yehudah-b-yechezkel» ≠ «rav-sheshet» by decide]
  omega

theorem recover (i j a b : Nat) (n : i+a=j+b) :
    total «rav-sheshet» i a = total «rav-sheshet» j b ↔ a=b := by
  simp [total]
  omega

end Talmud.AneinuTotals
