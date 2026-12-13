import VerifiedTalmud.Catalog

namespace Talmud.VisiblePreparation
open Catalog

/- SOURCE: Sukkah 11b:4–6.
MODELING: Model the proposed answer for Rav on the vine. Passing the distinct preparation and attachment objections alone does not settle the separate fringes difficulty. -/

def response (p : Person) (detached : Prop) (visible : Prop) := p=rav ∧ detached ∧ visible

def attachment (detached : Prop) := detached

theorem independentPreparationIssue (detached : Prop) (visible : Prop) : attachment detached ∧ ¬response rav detached visible ↔ detached ∧ ¬visible := by
  unfold response attachment at *
  grind

theorem whenVisibilityMatters (detached : Prop) : ¬(response rav detached True ↔ response rav detached False) ↔ detached := by
  unfold response at *
  grind

end Talmud.VisiblePreparation
