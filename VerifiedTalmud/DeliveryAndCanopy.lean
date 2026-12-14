import VerifiedTalmud.Catalog

namespace Talmud.DeliveryAndCanopy
open Catalog

/- SOURCE: Ketubot 48b:7–10.
MODELING: Contrast Yohanan's delivery rule with the teruma restriction, holding other conditions fixed for a priestly marriage. -/

def early (p : Person) (delivered : Prop) (eligible : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (delivered → eligible)

def late (canopy : Prop) (eligible : Prop) := eligible → canopy

theorem separatingTimeline (delivered : Prop) (canopy : Prop) (eligible : Prop) : delivered → ¬canopy → ¬(early «rabbi-yochanan-b-napacha» delivered eligible ∧ late canopy eligible) := by
  unfold early late at *
  grind

theorem overlap (delivered : Prop) (canopy : Prop) (eligible : Prop) : delivered → canopy → (early «rabbi-yochanan-b-napacha» delivered eligible ∧ late canopy eligible ↔ eligible) := by
  unfold early late at *
  grind

end Talmud.DeliveryAndCanopy
