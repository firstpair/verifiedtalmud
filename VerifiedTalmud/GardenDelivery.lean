import VerifiedTalmud.Catalog

namespace Talmud.GardenDelivery
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:1:1–2.
MODELING: Use the interpretation of hand as domain attributed to Ishmael. Exclude special receptacles in another’s premises and fix the recipient’s presence. -/

def covered (p : Person) (hand domain : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (hand ∨ domain)

theorem gap (h d : Prop) : covered «rabbi-yishmael-b-elisha» h d ∧ ¬h ↔ d ∧ ¬h := by
  unfold covered at *
  grind

theorem change (h : Prop) : covered «rabbi-yishmael-b-elisha» h True ∧ ¬covered «rabbi-yishmael-b-elisha» h False ↔ ¬h := by
  unfold covered at *
  grind

end Talmud.GardenDelivery
