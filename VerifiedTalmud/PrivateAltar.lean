import VerifiedTalmud.Catalog

namespace Talmud.PrivateAltar
open Catalog
set_option autoImplicit false

def objection (p : Person) (f v : Prop) := p=«rav-nahman-b-yitzhak» ∧ (f ∧ ¬v)

theorem alternative (f : Prop) : (¬ objection «rav-nahman-b-yitzhak» f True ∧ objection «rav-nahman-b-yitzhak» f False) ↔ f := by
  unfold objection at *
  grind

theorem inference (f v : Prop) (x : f) (h : ¬ objection «rav-nahman-b-yitzhak» f v) : v ∧ ¬(f → ¬v) ∧ objection «rav-nahman-b-yitzhak» f (¬v) := by
  unfold objection at *
  grind

end Talmud.PrivateAltar
