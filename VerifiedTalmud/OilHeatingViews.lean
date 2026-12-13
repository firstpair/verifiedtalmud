import VerifiedTalmud.Catalog

namespace Talmud.OilHeatingViews
open Catalog
set_option autoImplicit false

def warming (p : Person) (h j a : Prop) := (j ↔ ¬h) ∧ (p=«rav-yosef-b-chiyya» ∧ a ∨ p=«rav-nahman-b-yitzhak» ∧ ¬a)

theorem gap (h j a b : Prop) (x : warming «rav-yosef-b-chiyya» h j a) (y : warming «rav-nahman-b-yitzhak» h j b) : (a ∧ ¬b) ∧ ((a ↔ j) ↔ ¬h) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold warming at *
  grind

theorem distinguish (h j a b : Prop) (x : warming «rav-yosef-b-chiyya» h j a) (y : warming «rav-nahman-b-yitzhak» h j b) : ((b ↔ j) ↔ h) ∧ ¬(a ↔ b) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold warming at *
  grind

end Talmud.OilHeatingViews
