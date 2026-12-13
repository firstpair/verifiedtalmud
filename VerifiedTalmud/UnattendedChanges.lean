import VerifiedTalmud.Catalog

namespace Talmud.UnattendedChanges
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:2.
MODELING: Compare the colleagues' report in Rabbi Yohanan's name on unattended wine and pecked fruit after spontaneous change. The two cases are wine souring and fruit drying. Distinguish initial retention from retrospective status. -/

def retention (kept : Prop) := ¬kept

def retrospect (p : Person) (wine : Prop) (changed : Prop) (kept : Prop) (permitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (kept ∧ changed → (permitted ↔ ¬wine))

theorem retrospectivePermission (wine : Prop) (changed : Prop) (kept : Prop) (permitted : Prop) : retrospect «rabbi-yochanan-b-napacha» wine changed kept permitted → changed → (permitted ∧ ¬retention kept ↔ kept ∧ ¬wine) := by
  unfold retention retrospect at *
  grind

theorem evidenceMissing (wine : Prop) (changed : Prop) : (retrospect «rabbi-yochanan-b-napacha» wine changed True True ∧ retrospect «rabbi-yochanan-b-napacha» wine changed True False) ↔ ¬changed := by
  unfold retrospect at *
  grind

end Talmud.UnattendedChanges
