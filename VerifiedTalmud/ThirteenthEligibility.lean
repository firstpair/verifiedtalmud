import VerifiedTalmud.Catalog

namespace Talmud.ThirteenthEligibility
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:6:8.
MODELING: Combine Hila's report from Shmuel about death on the thirteenth with the stated consensus about prior fitness for Passover. No converse about the fourteenth is assumed. -/

def earlier (p : Person) (diedEarly : Prop) (peace : Prop) := p=«shmuel-(amora)» ∧ (diedEarly → peace)

def limitRule (eligible : Prop) (peace : Prop) := eligible → ¬peace

theorem exclusionByConsensus (diedEarly : Prop) (eligible : Prop) (peace : Prop) : earlier «shmuel-(amora)» diedEarly peace → limitRule eligible peace → diedEarly → ¬eligible := by
  unfold earlier limitRule at *
  grind

theorem timingAloneIsIncomplete (diedEarly : Prop) (eligible : Prop) : ¬diedEarly → ¬eligible → earlier «shmuel-(amora)» diedEarly True ∧ limitRule eligible True ∧ earlier «shmuel-(amora)» diedEarly False ∧ limitRule eligible False := by
  unfold earlier limitRule at *
  grind

end Talmud.ThirteenthEligibility
