import VerifiedTalmud.Catalog

namespace Talmud.WrittenInstructionsDistinction
open Catalog

/- SOURCE: Gittin 71a:11–12.
MODELING: Test handwriting as evidence in the two described domains. Gamliel's distinction is applied only to divorce after later loss of hearing, leaving gestures and the next objection separate. -/

def prior (written : Prop) (divorce : Prop) := written ∧ ¬divorce

def qualified (p : Person) (acquired : Prop) (written : Prop) (divorce : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ written ∧ (¬divorce ∨ acquired)

theorem addedCases (acquired : Prop) (written : Prop) (divorce : Prop) : qualified «rabban-shimon-b-gamliel-(ii)» acquired written divorce ∧ ¬prior written divorce ↔ acquired ∧ written ∧ divorce := by
  unfold prior qualified at *
  grind

theorem diagnosticUse (written : Prop) (divorce : Prop) : written → (¬(qualified «rabban-shimon-b-gamliel-(ii)» True written divorce ↔ qualified «rabban-shimon-b-gamliel-(ii)» False written divorce) ↔ divorce) := by
  unfold qualified at *
  grind

end Talmud.WrittenInstructionsDistinction
