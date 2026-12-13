import VerifiedTalmud.Catalog

namespace Talmud.DogCovering
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:7.
MODELING: Use the English corrective reading for the first purpose and leave mixed intentions unsettled. Attribute the paired directions to the report transmitted by Rav Judah. -/

def rules (p : Person) (punitive : Prop) (protective : Prop) (allowed : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (punitive → ¬allowed) ∧ (protective → allowed)

theorem mixedConflict (punitive : Prop) (protective : Prop) (allowed : Prop) : rules «rav-yehudah-b-yechezkel» punitive protective allowed → punitive → ¬protective := by
  unfold rules at *
  grind

theorem exclusiveIntent (punitive : Prop) (protective : Prop) (allowed : Prop) : ¬(punitive ↔ protective) → (rules «rav-yehudah-b-yechezkel» punitive protective allowed ↔ (allowed ↔ protective)) := by
  unfold rules at *
  grind

end Talmud.DogCovering
