import VerifiedTalmud.Catalog

namespace Talmud.RemainderOutside
open Catalog
set_option autoImplicit false

def scope (p : Person) (r o l : Prop) := p=«rabbi-nehemiyah» ∧ (r ∧ o → l)

theorem exception (r o l : Prop) (x : scope «rabbi-nehemiyah» r o l) (h : r ∧ o) : l ∧ ¬(r → ¬l) := by
  unfold scope at *
  grind

theorem independent (r o : Prop) : (scope «rabbi-nehemiyah» r o True ∧ scope «rabbi-nehemiyah» r o False) ↔ ¬r ∨ ¬o := by
  unfold scope at *
  grind

end Talmud.RemainderOutside
