import VerifiedTalmud.Catalog

namespace Talmud.CollateralTiming
open Catalog
set_option autoImplicit false

def scope (p : Person) (t a : Prop) := p=«rabbi-yitzhak» ∧ (¬t → a)

theorem undetermined (t : Prop) : scope «rabbi-yitzhak» t True ∧ scope «rabbi-yitzhak» t False ↔ t := by
  unfold scope at *
  grind

theorem negative (t a : Prop) (h : scope «rabbi-yitzhak» t a) (x : ¬a) : t ∧ ¬scope «rabbi-yitzhak» False a := by
  unfold scope at *
  grind

end Talmud.CollateralTiming
