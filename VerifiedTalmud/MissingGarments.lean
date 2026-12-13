import VerifiedTalmud.Catalog

namespace Talmud.MissingGarments
open Catalog
set_option autoImplicit false

def complete (p : Person) (b w : Prop) := p=«rav-nahman-b-yitzhak» ∧ b ∧ w

theorem shortfall (b w : Prop) (h : b ∨ w) : ¬complete «rav-nahman-b-yitzhak» b w ↔ (b ↔ ¬w) := by
  unfold complete at *
  grind

theorem correction (b w : Prop) (x : ¬complete «rav-nahman-b-yitzhak» b w) : complete «rav-nahman-b-yitzhak» True w ↔ w ∧ ¬b := by
  unfold complete at *
  grind

end Talmud.MissingGarments
