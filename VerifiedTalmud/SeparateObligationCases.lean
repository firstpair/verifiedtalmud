import VerifiedTalmud.Catalog

namespace Talmud.SeparateObligationCases
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:4:2.
MODELING: Model the first three resolutions offered before Jeremiah as independent routes, then compare the additional example of an offering displaced after designation. Only the listed explanations count. -/

def earlier (differentRoute : Prop) (differentTime : Prop) (conversion : Prop) := differentRoute ∨ differentTime ∨ conversion

def expanded (differentRoute : Prop) (differentTime : Prop) (conversion : Prop) (displaced : Prop) := differentRoute ∨ differentTime ∨ conversion ∨ displaced

theorem newCase (differentRoute : Prop) (differentTime : Prop) (conversion : Prop) (displaced : Prop) : ¬(earlier differentRoute differentTime conversion ↔ expanded differentRoute differentTime conversion displaced) ↔ displaced ∧ ¬differentRoute ∧ ¬differentTime ∧ ¬conversion := by
  unfold earlier expanded at *
  grind

theorem commonCircumstances (differentRoute : Prop) (differentTime : Prop) (conversion : Prop) (displaced : Prop) : ¬differentRoute → ¬conversion → expanded differentRoute differentTime conversion displaced → ¬displaced → differentTime := by
  unfold expanded at *
  grind

end Talmud.SeparateObligationCases
