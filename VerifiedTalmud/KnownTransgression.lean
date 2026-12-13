import VerifiedTalmud.Catalog

namespace Talmud.KnownTransgression
open Catalog

/- SOURCE: Shevuot 18b:15–16.
MODELING: Compare the baraita’s readings for two possible offenses each independently carrying liability. No additional barriers assumed. -/

def eitherCase (p : Person) (certain : Prop) := p=Person.eliezer ∧ certain

def specific (p : Person) (certain : Prop) (identified : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ certain ∧ identified

theorem disagreement (certain : Prop) (identified : Prop) : eitherCase Person.eliezer certain ∧ ¬specific «rabbi-yehoshua-b-hananyah» certain identified ↔ certain ∧ ¬identified := by
  unfold eitherCase specific at *
  grind

theorem identificationEffect (certain : Prop) : specific «rabbi-yehoshua-b-hananyah» certain True ↔ eitherCase Person.eliezer certain := by
  unfold eitherCase specific at *
  grind

end Talmud.KnownTransgression
