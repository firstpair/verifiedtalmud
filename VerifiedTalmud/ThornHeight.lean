import VerifiedTalmud.Catalog

namespace Talmud.ThornHeight
open Catalog
set_option autoImplicit false

def heightExemption (p : Person) (top thorns : Nat) :=
  p = «rav-pappa» ∧ thorns + 4 ≤ top

theorem difference (t h : Nat) :
    (4 ≤ t ∧ ¬heightExemption «rav-pappa» t h) ↔ 4 ≤ t ∧ t-4 < h := by
  unfold heightExemption at *
  grind

theorem shift (t h k : Nat) :
    heightExemption «rav-pappa» (t+k) (h+k) ↔ heightExemption «rav-pappa» t h := by
  unfold heightExemption at *
  grind

end Talmud.ThornHeight
