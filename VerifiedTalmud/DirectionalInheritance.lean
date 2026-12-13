import VerifiedTalmud.Catalog

namespace Talmud.DirectionalInheritance
open Catalog
set_option autoImplicit false

def oneWay (i o : Prop) := (i ∧ ¬o)

theorem reverse (i o : Prop) (h : oneWay i o) : ¬oneWay o i ∧ (o ∨ i) ∧ ¬(o ∧ i) := by
  unfold oneWay at *
  grind

theorem classify (i o : Prop) : (oneWay i o ∨ oneWay o i) ↔ ¬(i ↔ o) := by
  unfold oneWay at *
  grind

end Talmud.DirectionalInheritance
