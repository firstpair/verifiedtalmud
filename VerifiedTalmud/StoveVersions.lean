import VerifiedTalmud.Catalog

namespace Talmud.StoveVersions
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:2.
MODELING: Compare retention on the prepared stove in Meir’s and Judah’s versions. False dish denotes hot water only. -/

def meir (p : Person) (hillelSchool : Prop) (dish : Prop) := p=«rabbi-meir» ∧ hillelSchool ∧ ¬dish

def judah (p : Person) (hillelSchool : Prop) (dish : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (hillelSchool ∨ ¬dish)

theorem addedPermissions (hillelSchool : Prop) (dish : Prop) : judah «rabbi-yehudah-b-ilai» hillelSchool dish ∧ ¬meir «rabbi-meir» hillelSchool dish ↔ (hillelSchool ↔ dish) := by
  unfold meir judah at *
  grind

theorem overlap (hillelSchool : Prop) (dish : Prop) : meir «rabbi-meir» hillelSchool dish ∧ judah «rabbi-yehudah-b-ilai» hillelSchool dish ↔ hillelSchool ∧ ¬dish := by
  unfold meir judah at *
  grind

end Talmud.StoveVersions
