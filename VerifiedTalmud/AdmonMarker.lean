import VerifiedTalmud.Catalog

namespace Talmud.AdmonMarker
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:6:1–2.
MODELING: Admon distinguishes witnessing a sale from acknowledging a field as a boundary. Compare the sages' stricter rule on a sale with the extension to a signed marker made for others. -/

def admonMarker (p : Person) (sale : Prop) (marker : Prop) (signed : Prop) (loseRight : Prop) := p=«admon» ∧ (signed ∧ (loseRight ↔ marker) ∧ (marker ∨ sale))

theorem criterion (sale : Prop) (marker : Prop) (signed : Prop) : admonMarker «admon» sale marker signed False ↔ signed ∧ sale ∧ ¬marker := by
  unfold admonMarker at *
  grind

theorem consequence (sale : Prop) (marker : Prop) (signed : Prop) : admonMarker «admon» sale marker signed True ↔ signed ∧ marker := by
  unfold admonMarker at *
  grind

end Talmud.AdmonMarker
