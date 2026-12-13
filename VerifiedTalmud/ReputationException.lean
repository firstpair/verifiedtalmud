import VerifiedTalmud.Catalog

namespace Talmud.ReputationException
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:9:1–2.
MODELING: Use the distinction between pain and praise to test extending the first-night rule to the reputation case. Distinction denotes a specific contested instance of taking honor without warrant. -/

def broad (willing : Prop) (canAct : Prop) := willing → canAct

def limit (p : Person) (distinction : Prop) (canAct : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (distinction → ¬canAct)

theorem restrictedExtension (willing : Prop) (distinction : Prop) (canAct : Prop) : broad willing canAct → limit «rabban-shimon-b-gamliel-(ii)» distinction canAct → distinction → ¬willing := by
  unfold broad limit at *
  grind

theorem conflictWitness (willing : Prop) (distinction : Prop) (canAct : Prop) : willing → distinction → (limit «rabban-shimon-b-gamliel-(ii)» distinction canAct ↔ ¬broad willing canAct) := by
  unfold broad limit at *
  grind

end Talmud.ReputationException
