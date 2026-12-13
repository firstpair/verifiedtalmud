import VerifiedTalmud.Catalog

namespace Talmud.WindAndVisibility
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:6:5.
MODELING: Contrast a strict reading of the certificate's ground visibility with Abahu's sufficiency of visibility on exit. Assume the wind in the example prevents observation on the ground. -/

def reply (p : Person) (seen : Prop) (valid : Prop) := p=«rabbi-abahu» ∧ (seen → valid)

def requirement (ground : Prop) (valid : Prop) := valid → ground

theorem weatherCounterexample (seen : Prop) (ground : Prop) (wind : Prop) (valid : Prop) : reply «rabbi-abahu» seen valid → seen → wind → (wind → ¬ground) → ¬requirement ground valid := by
  unfold reply requirement at *
  grind

theorem reconciliationCriterion (seen : Prop) (ground : Prop) (valid : Prop) : reply «rabbi-abahu» seen valid → seen → (requirement ground valid ↔ ground) := by
  unfold reply requirement at *
  grind

end Talmud.WindAndVisibility
