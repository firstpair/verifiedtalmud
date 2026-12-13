import VerifiedTalmud.Catalog

namespace Talmud.ChamberOpenings
open Catalog

/- SOURCE: Yoma 25a:6–8.
MODELING: Reconstruct Abaye's exclusion of a single opening. Assume some opening, a nonroyal seated elder and a lottery confined to sacred space. A sole opening controls both halves. Count directions, not individual doors. -/

def uses (p : Person) (eastHoly : Prop) (westHoly : Prop) := p=abaye ∧ eastHoly ∧ ¬westHoly

def doors (eastHoly : Prop) (westHoly : Prop) (holyDoor : Prop) (ordinaryDoor : Prop) := (holyDoor ∨ ordinaryDoor) ∧ (¬ordinaryDoor → westHoly) ∧ (¬holyDoor → ¬eastHoly)

theorem bothAspectsRequired (eastHoly : Prop) (westHoly : Prop) (holyDoor : Prop) (ordinaryDoor : Prop) : uses abaye eastHoly westHoly → doors eastHoly westHoly holyDoor ordinaryDoor → holyDoor ∧ ordinaryDoor := by
  unfold uses doors at *
  grind

theorem whyOneActivityCannotSuffice (eastHoly : Prop) (westHoly : Prop) (holyDoor : Prop) (ordinaryDoor : Prop) : doors eastHoly westHoly holyDoor ordinaryDoor → ¬(holyDoor ↔ ordinaryDoor) → ¬uses abaye eastHoly westHoly ∧ (¬ordinaryDoor → westHoly) ∧ (¬holyDoor → ¬eastHoly) := by
  unfold uses doors at *
  grind

end Talmud.ChamberOpenings
