import VerifiedTalmud.Catalog

namespace Talmud.ConsolationDistinction
open Catalog

/- SOURCE: Ketubot 10b:5–6.
MODELING: Model the distinction between Hanina's adverse consideration and the suggested benefit of avoiding uncertainty under the positive version of Gamliel's reply. Keep these as textual assessments only. -/

def benefit (p : Person) (uncertainty : Prop) (consolation : Prop) := p=«rabban-gamliel» ∧ (¬uncertainty → consolation)

def blanket (concern : Prop) (consolation : Prop) := concern → ¬consolation

theorem conflictOfAssessments (concern : Prop) (uncertainty : Prop) (consolation : Prop) : concern → (benefit «rabban-gamliel» uncertainty consolation ∧ blanket concern consolation ↔ uncertainty ∧ ¬consolation) := by
  unfold benefit blanket at *
  grind

theorem noSimpleContradiction (concern : Prop) (uncertainty : Prop) : ¬uncertainty → concern → benefit «rabban-gamliel» uncertainty True ∧ ¬blanket concern True := by
  unfold benefit blanket at *
  grind

end Talmud.ConsolationDistinction
