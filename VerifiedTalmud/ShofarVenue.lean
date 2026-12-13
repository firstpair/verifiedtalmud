import VerifiedTalmud.Catalog

namespace Talmud.ShofarVenue
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 4:10:4.
MODELING: Model proposed timing reconciliation and the Sabbath objection. Sabbath counts here as no time left, yet its report selects blessings. -/

def timing (timeLeft : Prop) (preferHorn : Prop) := (preferHorn ↔ ¬timeLeft)

def venue (p : Person) (preferHorn : Prop) := p=«rabbi-yehoshua-b-levi» ∧ preferHorn

def counter (timeLeft : Prop) (sabbath : Prop) (preferHorn : Prop) := sabbath ∧ ¬timeLeft ∧ ¬preferHorn

theorem incompatibleWitness (timeLeft : Prop) (sabbath : Prop) (preferHorn : Prop) : counter timeLeft sabbath preferHorn → ¬timing timeLeft preferHorn ∧ ¬venue «rabbi-yehoshua-b-levi» preferHorn := by
  unfold timing venue counter at *
  grind

theorem reconciliationCost (timeLeft : Prop) (preferHorn : Prop) : timing timeLeft preferHorn → ¬venue «rabbi-yehoshua-b-levi» preferHorn → timeLeft := by
  unfold timing venue at *
  grind

end Talmud.ShofarVenue
