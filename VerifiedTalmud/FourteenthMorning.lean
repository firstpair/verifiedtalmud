import VerifiedTalmud.Catalog

namespace Talmud.FourteenthMorning
open Catalog

/- SOURCE: Zevachim 11b:16.
MODELING: For the wrongly designated Passover offering compare Rabbi Yehoshua's assimilation to the thirteenth with Ben Beteira's assimilation to the afternoon. First vary the comparator judgments, then impose the stated contrast. -/

def previous (p : Person) (previousValid : Prop) (morningValid : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (morningValid ↔ previousValid)

def afternoon (laterValid : Prop) (morningValid : Prop) := morningValid ↔ laterValid

theorem whenAnalogiesDecide (previousValid : Prop) (laterValid : Prop) (morningValid : Prop) : ¬(previous «rabbi-yehoshua-b-hananyah» previousValid morningValid ↔ afternoon laterValid morningValid) ↔ ¬(previousValid ↔ laterValid) := by
  unfold previous afternoon at *
  grind

theorem directionOfTheRuling (previousValid : Prop) (laterValid : Prop) (morningValid : Prop) : previousValid → ¬laterValid → (previous «rabbi-yehoshua-b-hananyah» previousValid morningValid ↔ morningValid) ∧ (afternoon laterValid morningValid ↔ ¬morningValid) := by
  unfold previous afternoon at *
  grind

end Talmud.FourteenthMorning
