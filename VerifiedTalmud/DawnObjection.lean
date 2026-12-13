import VerifiedTalmud.Catalog

namespace Talmud.DawnObjection
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:5:6.
MODELING: Restrict the one blessing to the Torah and lights candidates. Samuel the brother of Berekhiah objects to a lights blessing before daylight. -/

def choice (p : Person) (torah : Prop) (lights : Prop) (daylight : Prop) := p=«rebbi-samuel-the-brother-of-rebbi-berekhiah1» ∧ (torah ∨ lights) ∧ ¬(torah ∧ lights) ∧ (lights → daylight)

theorem predawnSelection (torah : Prop) (lights : Prop) : choice «rebbi-samuel-the-brother-of-rebbi-berekhiah1» torah lights False ↔ torah ∧ ¬lights := by
  unfold choice at *
  grind

theorem afterLight  : choice «rebbi-samuel-the-brother-of-rebbi-berekhiah1» True False True ∧ choice «rebbi-samuel-the-brother-of-rebbi-berekhiah1» False True True := by
  unfold choice at *
  grind

end Talmud.DawnObjection
