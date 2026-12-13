import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryRecitation
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:9:4.
MODELING: Test the blanket censure against the defense attributed to Gamliel for retaining acceptance of divine sovereignty. Censure is the proposed rebuke, not liability. -/

def general (exempt : Prop) (acts : Prop) (censure : Prop) := exempt ∧ acts → censure

def defense (p : Person) (acts : Prop) (censure : Prop) (kingship : Prop) := p=«rabban-gamliel» ∧ (acts ∧ kingship → ¬censure)

theorem conflictingDemands (exempt : Prop) (acts : Prop) (censure : Prop) (kingship : Prop) : exempt → acts → kingship → ¬(general exempt acts censure ∧ defense «rabban-gamliel» acts censure kingship) := by
  unfold general defense at *
  grind

theorem costOfReconciliation (exempt : Prop) (acts : Prop) (censure : Prop) (kingship : Prop) : exempt → acts → (general exempt acts censure ∧ defense «rabban-gamliel» acts censure kingship ↔ censure ∧ ¬kingship) := by
  unfold general defense at *
  grind

end Talmud.VoluntaryRecitation
