import VerifiedTalmud.Catalog

namespace Talmud.MissingSandal
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:9.
MODELING: Abba’s rationale concerns what observers may suppose from a single sandal. Separate suspicion from actual carrying. -/

def concern (p : Person) (observed : Prop) (suspicion : Prop) := p=«rabbi-abba» ∧ (observed → suspicion)

def accurate (suspicion : Prop) (carried : Prop) := suspicion → carried

theorem falsePositive (observed : Prop) (suspicion : Prop) (carried : Prop) : concern «rabbi-abba» observed suspicion → observed → ¬carried → ¬accurate suspicion carried := by
  unfold concern accurate at *
  grind

theorem behaviorNotEstablished (observed : Prop) (suspicion : Prop) (carried : Prop) : concern «rabbi-abba» observed suspicion → observed → (accurate suspicion carried ↔ carried) := by
  unfold concern accurate at *
  grind

end Talmud.MissingSandal
