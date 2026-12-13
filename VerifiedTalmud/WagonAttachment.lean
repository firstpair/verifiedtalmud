import VerifiedTalmud.Catalog

namespace Talmud.WagonAttachment
open Catalog

/- SOURCE: Bava Batra 78b:2–3.
MODELING: Abbahu reconciles the reports by attachment. Model the proposed further analogy only conditionally on parallel circumstances. -/

def reading (p : Person) (attached : Prop) (included : Prop) := p=«rabbi-abahu» ∧ (included ↔ attached)

def analogy (attached : Prop) (sameCase : Prop) (vessels : Prop) := sameCase → (attached ↔ vessels)

theorem conditionalExclusion (attached : Prop) (included : Prop) (sameCase : Prop) (vessels : Prop) : reading «rabbi-abahu» attached included → analogy attached sameCase vessels → sameCase → ¬included → ¬vessels := by
  unfold reading analogy at *
  grind

theorem analogyCost (attached : Prop) (included : Prop) (sameCase : Prop) (vessels : Prop) : reading «rabbi-abahu» attached included → analogy attached sameCase vessels → vessels → ¬included → ¬sameCase := by
  unfold reading analogy at *
  grind

end Talmud.WagonAttachment
