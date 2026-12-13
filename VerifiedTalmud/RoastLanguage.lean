import VerifiedTalmud.Catalog

namespace Talmud.RoastLanguage
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:2:1.
MODELING: Use Judah’s parallel narrow terms for roasted and scalded food. The broader wording includes all food prepared by that method. Analyze a pair of matching vows together. -/

def covered (p : Person) (roast scald meat wide : Prop) :=
 p=«rabbi-yehudah-b-ilai» ∧ (roast ∨ scald) ∧ (wide ∨ meat)

theorem difference (r s m : Prop) : covered «rabbi-yehudah-b-ilai» r s m True ∧ ¬covered «rabbi-yehudah-b-ilai» r s m False ↔ ¬m ∧ (r ∨ s) := by
  unfold covered at *
  grind

theorem identify (r s m : Prop) (h : r ∨ s) : (covered «rabbi-yehudah-b-ilai» r s m True ↔ covered «rabbi-yehudah-b-ilai» r s m False) ↔ m := by
  unfold covered at *
  grind

end Talmud.RoastLanguage
