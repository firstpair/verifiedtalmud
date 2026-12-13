import VerifiedTalmud.Catalog

namespace Talmud.CourtRelocation
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 4:2:1–3.
MODELING: For Jabneh distinguish Joshua ben Levi’s relocation report from Yose’s unanswered boundary questions. Assume a move has happened. Compare two possible definitions of a place change using house and room changes. -/

def suspended (p : Person) (house room countRooms : Prop) :=
 p=«rabbi-yehoshua-b-levi» ∧ (house ∨ (room ∧ countRooms))

theorem difference (h r : Prop) : suspended «rabbi-yehoshua-b-levi» h r True ∧ ¬suspended «rabbi-yehoshua-b-levi» h r False ↔ r ∧ ¬h := by
  unfold suspended at *
  grind

theorem robust (h r : Prop) : (∀ c, suspended «rabbi-yehoshua-b-levi» h r c) ↔ h := by
  unfold suspended
  constructor
  · intro k; specialize k False; grind
  · grind

end Talmud.CourtRelocation
