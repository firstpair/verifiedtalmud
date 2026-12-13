import VerifiedTalmud.Catalog

namespace Talmud.BlessingClassification
open Catalog
set_option autoImplicit false

def study (p : Person) (k d : Prop) := p=«rav-nahman-b-yitzhak» ∧ (¬k ∨ d)

theorem difference (k d : Prop) : (study «rav-nahman-b-yitzhak» k d ∧ ¬ study «rav-nahman-b-yitzhak» k False) ↔ k ∧ d := by
  unfold study at *
  grind

theorem uniform (d : Prop) : (study «rav-nahman-b-yitzhak» True d ↔ study «rav-nahman-b-yitzhak» False d) ↔ d := by
  unfold study at *
  grind

end Talmud.BlessingClassification
