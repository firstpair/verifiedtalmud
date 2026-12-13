import VerifiedTalmud.Catalog

namespace Talmud.GarmentRemnants
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:8:4.
MODELING: Contrast the two reports on rags for the two stated classes. False rebel indicates the reputation case. Joshua ben Levi’s report also denies maintenance. -/

def first (rebel : Prop) (rags : Prop) := rags ↔ rebel

def second (p : Person) (rags : Prop) (food : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ¬rags ∧ ¬food

theorem concurrence (rebel : Prop) (rags : Prop) (food : Prop) : first rebel rags ∧ second «rabbi-yehoshua-b-levi» rags food ↔ ¬rebel ∧ ¬rags ∧ ¬food := by
  unfold first second at *
  grind

theorem alternativeGround (rebel : Prop) (rags : Prop) (food : Prop) : first rebel rags → (¬second «rabbi-yehoshua-b-levi» rags food ↔ rebel ∨ food) := by
  unfold first second at *
  grind

end Talmud.GarmentRemnants
