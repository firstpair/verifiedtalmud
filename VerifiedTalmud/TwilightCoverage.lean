import VerifiedTalmud.Catalog

namespace Talmud.TwilightCoverage
open Catalog
set_option autoImplicit false

def covered (p : Person) (j y : Prop) := p=«rabbi-yose-b-chalafta» ∧ j ∧ y

theorem gap (j y : Prop) : j ∧ ¬covered «rabbi-yose-b-chalafta» j y ↔ j ∧ ¬y := by
  unfold covered at *
  grind

theorem infer (j y : Prop) (a : ¬covered «rabbi-yose-b-chalafta» j y) (h : j ∨ y) : (j ↔ ¬y) ∧ (y ↔ ¬j) := by
  unfold covered at *
  grind

end Talmud.TwilightCoverage
