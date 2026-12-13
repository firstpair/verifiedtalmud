import VerifiedTalmud.Catalog

namespace Talmud.CodedHouseBlessing
open Catalog

/- SOURCE: Moed Katan 9b:4–6.
MODELING: Read the two dwelling expressions in the father's explanation as alternatives for this world and the next. Treat occupation as exclusive in this comparison, with no attribution from a supplied English name. -/

def roles (occupiedHouse : Prop) (occupiedLodging : Prop) (alive : Prop) := (occupiedLodging ↔ alive) ∧ (occupiedHouse ↔ ¬alive)

def wish (occupiedHouse : Prop) (occupiedLodging : Prop) := ¬occupiedHouse ∧ occupiedLodging

theorem reversalOfApparentSense (occupiedHouse : Prop) (occupiedLodging : Prop) (alive : Prop) : roles occupiedHouse occupiedLodging alive → (wish occupiedHouse occupiedLodging ↔ alive) := by
  unfold roles wish at *
  grind

theorem importanceOfTheReferents (occupiedHouse : Prop) (occupiedLodging : Prop) (alive : Prop) : roles occupiedHouse occupiedLodging alive → (wish occupiedLodging occupiedHouse ↔ ¬alive) ∧ ¬(wish occupiedHouse occupiedLodging ↔ wish occupiedLodging occupiedHouse) := by
  unfold roles wish at *
  grind

end Talmud.CodedHouseBlessing
