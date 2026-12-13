import VerifiedTalmud.Catalog

namespace Talmud.ConditionReading
open Catalog
set_option autoImplicit false

def weak (p : Person) (f v : Prop) := p=«rav-nahman-b-yitzhak» ∧ (f → v)

theorem gap (f v : Prop) : weak «rav-nahman-b-yitzhak» f v ∧ ¬(v → f) ↔ ¬f ∧ v := by
  unfold weak at *
  grind

theorem strong (f v : Prop) (h : weak «rav-nahman-b-yitzhak» f v) : ((¬f → ¬v) ↔ (v ↔ f)) := by
  unfold weak at *
  grind

end Talmud.ConditionReading
