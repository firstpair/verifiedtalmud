import VerifiedTalmud.Catalog

namespace Talmud.GroomingDecrees
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:1:2.
MODELING: Contrast the quoted festival exceptions with the Thursday exception for the service week justified by the report in Yohanan’s name. Returning includes the two arrival cases. Test each list separately. -/

def festival (returning : Prop) (released : Prop) := returning ∨ released

def watchRule (p : Person) (thursday : Prop) := p=«rabbi-yochanan-b-napacha» ∧ thursday

theorem differenceOfCalendars (returning : Prop) (released : Prop) (thursday : Prop) : watchRule «rabbi-yochanan-b-napacha» thursday ∧ ¬festival returning released ↔ thursday ∧ ¬returning ∧ ¬released := by
  unfold festival watchRule at *
  grind

theorem uniformBan (returning : Prop) (released : Prop) (thursday : Prop) : ¬watchRule «rabbi-yochanan-b-napacha» thursday ∧ ¬festival returning released ↔ ¬thursday ∧ ¬returning ∧ ¬released := by
  unfold festival watchRule at *
  grind

end Talmud.GroomingDecrees
