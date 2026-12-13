import VerifiedTalmud.Catalog

namespace Talmud.GarmentCare
open Catalog

/- SOURCE: Shabbat 147a:1–3.
MODELING: Apply the cloak conditions to Yosef’s stated absence of concern for the garment. The two other conditions are new and black. -/

def garmentCare (p : Person) (fresh : Prop) (black : Prop) (cares : Prop) := p=«rav-yosef-b-chiyya» ∧ (fresh ∧ black ∧ cares)

theorem criterion (fresh : Prop) (black : Prop) : garmentCare «rav-yosef-b-chiyya» fresh black True ∧ ¬garmentCare «rav-yosef-b-chiyya» fresh black False ↔ fresh ∧ black := by
  unfold garmentCare at *
  grind

theorem consequence (fresh : Prop) (black : Prop) (cares : Prop) (h : fresh ∧ cares) : ¬garmentCare «rav-yosef-b-chiyya» fresh black cares ↔ ¬black := by
  unfold garmentCare at *
  grind

end Talmud.GarmentCare
