import VerifiedTalmud.Catalog

namespace Talmud.ExplicitBetrothalDispute
open Catalog

/- SOURCE: Kiddushin 59b:18–19.
MODELING: Encode the suggested reconciliations as possible explanations, not actual concessions. Rav's concession is entertained for an act of drawing near, Shmuel's when delayed effect is possible. -/

def ravScope (p : Person) (distant : Prop) (ravConcedes : Prop) := p=rav ∧ (ravConcedes → ¬distant)

def second (p : Person) (delayValid : Prop) (shmuelConcedes : Prop) := p=«shmuel-(amora)» ∧ (shmuelConcedes → delayValid)

theorem bothMotivesAvailable (distant : Prop) (delayValid : Prop) : ravScope rav distant True ∧ second «shmuel-(amora)» delayValid True ↔ ¬distant ∧ delayValid := by
  unfold ravScope second at *
  grind

theorem whyExplicitStatementsMatter (distant : Prop) (delayValid : Prop) : ¬distant → delayValid → ravScope rav distant True ∧ second «shmuel-(amora)» delayValid False ∧ ravScope rav distant False ∧ second «shmuel-(amora)» delayValid True := by
  unfold ravScope second at *
  grind

end Talmud.ExplicitBetrothalDispute
