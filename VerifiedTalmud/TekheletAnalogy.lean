import VerifiedTalmud.Catalog

namespace Talmud.TekheletAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:2:3.
MODELING: Use one proposition for each successive comparison beginning with tekhelet. Consider the chain to the throne separately from its sapphire extension without assuming similarity is transitive. -/

def route (p : Person) (sea : Prop) (grass : Prop) (sky : Prop) (throne : Prop) := p=«rabbi-meir» ∧ sea ∧ grass ∧ sky ∧ throne

def whole (sea : Prop) (grass : Prop) (sky : Prop) (throne : Prop) (sapphire : Prop) := sea ∧ grass ∧ sky ∧ throne ∧ sapphire

theorem reachOfTheFinalComparison (sea : Prop) (grass : Prop) (sky : Prop) (throne : Prop) (sapphire : Prop) : route «rabbi-meir» sea grass sky throne ∧ ¬whole sea grass sky throne sapphire ↔ sea ∧ grass ∧ sky ∧ throne ∧ ¬sapphire := by
  unfold route whole at *
  grind

theorem necessaryIntermediateLink (sea : Prop) (grass : Prop) (sky : Prop) (throne : Prop) : sea → sky → throne → (route «rabbi-meir» sea grass sky throne ↔ grass) := by
  unfold route at *
  grind

end Talmud.TekheletAnalogy
