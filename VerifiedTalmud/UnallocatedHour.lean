import VerifiedTalmud.Catalog

namespace Talmud.UnallocatedHour
open Catalog

/- SOURCE: Menachot 99b:18.
MODELING: Ishmael’s reply to Ben Dama requires a slot outside day and night. Exhaustive coverage is the decisive premise, not how much has already been learned. -/

def slot (p : Person) (day : Prop) (night : Prop) (permitted : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (permitted → ¬day ∧ ¬night)

theorem noAvailableHour (day : Prop) (night : Prop) (permitted : Prop) : slot «rabbi-yishmael-b-elisha» day night permitted → day ∨ night → ¬permitted := by
  unfold slot at *
  grind

theorem exactPremise (day : Prop) (night : Prop) : slot «rabbi-yishmael-b-elisha» day night True ↔ ¬(day ∨ night) := by
  unfold slot at *
  grind

end Talmud.UnallocatedHour
