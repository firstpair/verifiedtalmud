import VerifiedTalmud.Catalog

namespace Talmud.AuthorizingSpeech
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:6:1.
MODELING: For the ambiguous authorization in the narrative, use only the Sages' two conditional verdicts transmitted by Rabban Simeon. Do not assume the causes are known or exhaustive. -/

def report (p : Person) (voluntary : Prop) (wind : Prop) (valid : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (voluntary → valid) ∧ (wind → ¬valid)

theorem incompatibleExplanations (voluntary : Prop) (wind : Prop) (valid : Prop) : report «rabban-shimon-b-gamliel-(ii)» voluntary wind valid → ¬(voluntary ∧ wind) := by
  unfold report at *
  grind

theorem underdeterminedCause (voluntary : Prop) (wind : Prop) : report «rabban-shimon-b-gamliel-(ii)» voluntary wind True ∧ report «rabban-shimon-b-gamliel-(ii)» voluntary wind False ↔ ¬voluntary ∧ ¬wind := by
  unfold report at *
  grind

end Talmud.AuthorizingSpeech
