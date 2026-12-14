import VerifiedTalmud.Catalog

namespace Talmud.CarobExceptionScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (s e o : Prop) := p=«rav-sheshet» ∧ ((o ↔ s ∧ ¬e))

theorem other_fields (e : Prop) : scope «rav-sheshet» False e False ∧ ¬(scope «rav-sheshet» False e True) ∧ ¬(scope «rav-sheshet» False False True) := by
  unfold scope at *
  grind

theorem inference (s o : Prop) (x : scope «rav-sheshet» s False o) : (o ↔ s) ∧ (scope «rav-sheshet» False True False ∧ scope «rav-sheshet» True True False) := by
  unfold scope at *
  grind

end Talmud.CarobExceptionScope
