import VerifiedTalmud.Catalog

namespace Talmud.CompetingMotive
open Catalog
set_option autoImplicit false

def reason (p : Person) (d o : Prop) := p=«rav-nahman-b-yitzhak» ∧ (d ∨ o)

theorem alternative (o : Prop) : reason «rav-nahman-b-yitzhak» False o ∧ reason «rav-nahman-b-yitzhak» True o ↔ o := by
  unfold reason at *
  grind

theorem infer (d o : Prop) (h : reason «rav-nahman-b-yitzhak» d o) (k : ¬o) : d ∧ ¬reason «rav-nahman-b-yitzhak» False o := by
  unfold reason at *
  grind

end Talmud.CompetingMotive
