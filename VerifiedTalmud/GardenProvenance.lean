import VerifiedTalmud.Catalog

namespace Talmud.GardenProvenance
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:12.
MODELING: Analyze Yehoshua ben Levi's purchasing restriction and the challenge to confidence in provenance. Assume the earlier ownership claim defeats a specific assurance but need not change the garden's current name. -/

def instruction (p : Person) (purchase : Prop) (identified : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (purchase → identified)

def challenge (priorOwner : Prop) (secure : Prop) := priorOwner → ¬secure

theorem labelIsInsufficient (purchase : Prop) (identified : Prop) (priorOwner : Prop) (secure : Prop) : instruction «rabbi-yehoshua-b-levi» purchase identified → purchase → challenge priorOwner secure → priorOwner → identified ∧ ¬secure := by
  unfold instruction challenge at *
  grind

theorem strongerConditionNeeded (purchase : Prop) (identified : Prop) (priorOwner : Prop) (secure : Prop) : instruction «rabbi-yehoshua-b-levi» purchase identified → challenge priorOwner secure → priorOwner → (identified → secure) → ¬purchase := by
  unfold instruction challenge at *
  grind

end Talmud.GardenProvenance
