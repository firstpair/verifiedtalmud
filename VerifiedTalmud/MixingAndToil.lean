import VerifiedTalmud.Catalog

namespace Talmud.MixingAndToil
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:7:3.
MODELING: Compare the two rationales in the discussion of weddings. Use the reported toil explanation from Abbahu and keep actual overlap distinct from preparatory work. -/

def joy (addedJoy : Prop) (festival : Prop) := festival ∧ addedJoy

def burden (p : Person) (extraWork : Prop) (festival : Prop) := p=«rabbi-abahu» ∧ festival ∧ extraWork

theorem differentObjections (addedJoy : Prop) (extraWork : Prop) (festival : Prop) : ¬(joy addedJoy festival ↔ burden «rabbi-abahu» extraWork festival) ↔ festival ∧ ¬(addedJoy ↔ extraWork) := by
  unfold joy burden at *
  grind

theorem removingToil (addedJoy : Prop) (festival : Prop) : joy addedJoy festival ∧ ¬burden «rabbi-abahu» False festival ↔ festival ∧ addedJoy := by
  unfold joy burden at *
  grind

end Talmud.MixingAndToil
