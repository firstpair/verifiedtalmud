import VerifiedTalmud.Catalog

namespace Talmud.NailsAndOccasions
open Catalog

/- SOURCE: Moed Katan 17b:17–19.
MODELING: Compare permission for trimming nails under Ulla's split adoption of Yehuda in mourning and Yose on the festival. Assume just one of the two contexts is active. -/

def splitRule (p : Person) (mourning : Prop) (festival : Prop) := p=«ulla» ∧ festival ∧ ¬mourning

def judah (p : Person) (mourning : Prop) (festival : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬festival ∧ ¬mourning

def yose (p : Person) (mourning : Prop) (festival : Prop) := p=«rabbi-yose-b-chalafta» ∧ (festival ∨ mourning)

theorem whichPermissionIsAdded (mourning : Prop) (festival : Prop) : splitRule «ulla» mourning festival ∧ ¬judah «rabbi-yehudah-b-ilai» mourning festival ↔ festival ∧ ¬mourning := by
  unfold splitRule judah at *
  grind

theorem whichPermissionIsWithheld (mourning : Prop) (festival : Prop) : ¬(mourning ∧ festival) → (yose «rabbi-yose-b-chalafta» mourning festival ∧ ¬splitRule «ulla» mourning festival ↔ mourning) := by
  unfold splitRule yose at *
  grind

end Talmud.NailsAndOccasions
