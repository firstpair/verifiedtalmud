import VerifiedTalmud.Catalog

namespace Talmud.OverflowNeutral
open Catalog

/- SOURCE: Menachot 88a:5–8.
MODELING: Compare Yohanan’s proposed link between sizing order and overflow sanctity with Abaye’s possibility of a common ruling despite opposite orders. No attempt to decide the meaning of fullness. -/

def orderView (p : Person) (firstAscending : Prop) (secondAscending : Prop) (firstHoly : Prop) (secondHoly : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (firstAscending ↔ firstHoly) ∧ (secondAscending ↔ secondHoly)

def sameStatus (p : Person) (firstHoly : Prop) (secondHoly : Prop) := p=abaye ∧ (firstHoly ↔ secondHoly)

theorem discriminatingReports (firstAscending : Prop) (secondAscending : Prop) (firstHoly : Prop) (secondHoly : Prop) : ¬(firstAscending ↔ secondAscending) → orderView «rabbi-yochanan-b-napacha» firstAscending secondAscending firstHoly secondHoly → ¬sameStatus abaye firstHoly secondHoly := by
  unfold orderView sameStatus at *
  grind

theorem hiddenOrderAssumption (firstAscending : Prop) (secondAscending : Prop) (firstHoly : Prop) (secondHoly : Prop) : sameStatus abaye firstHoly secondHoly → (firstAscending ↔ firstHoly) → (orderView «rabbi-yochanan-b-napacha» firstAscending secondAscending firstHoly secondHoly ↔ (firstAscending ↔ secondAscending)) := by
  unfold orderView sameStatus at *
  grind

end Talmud.OverflowNeutral
