import VerifiedTalmud.Catalog

namespace Talmud.WaterRecipients
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 24:3:1.
MODELING: Sort the listed animal groups by whether water may be placed before them. Compare the two pigeon groups explicitly and leave unlisted birds outside the model. -/

def waterRecipients (geese : Prop) (fowl : Prop) (pigeon : Prop) (domestic : Prop) := geese ∨ fowl ∨ (pigeon ∧ domestic)

theorem criterion (geese : Prop) (fowl : Prop) (pigeon : Prop) : waterRecipients geese fowl pigeon True ∧ ¬waterRecipients geese fowl pigeon False ↔ pigeon ∧ ¬geese ∧ ¬fowl := by
  unfold waterRecipients at *
  grind

theorem consequence (geese : Prop) (fowl : Prop) (pigeon : Prop) (domestic : Prop) : waterRecipients geese fowl pigeon domestic ↔ waterRecipients fowl geese pigeon domestic := by
  unfold waterRecipients at *
  grind

end Talmud.WaterRecipients
