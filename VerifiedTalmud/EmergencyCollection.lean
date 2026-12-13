import VerifiedTalmud.Catalog
/-! 89b:2–4. SOURCE reconstruction with witnesses to the divorce. MODELING presentation of the writ for the principal as distinct from the supplement. -/
namespace Talmud.EmergencyCollection
open Catalog

def principal (t : Person) (witnesses writ danger : Prop) :=
  t = «rabban-shimon-b-gamliel-(ii)» ∧ witnesses ∧ (writ ∨ danger)

theorem effect (w d : Prop) :
    principal «rabban-shimon-b-gamliel-(ii)» w d True ∧ ¬ principal «rabban-shimon-b-gamliel-(ii)» w d False ↔ w ∧ ¬ d := by
  simp [principal]
  grind

theorem noProof (d : Prop) : ¬ principal «rabban-shimon-b-gamliel-(ii)» False d True := by simp [principal]

theorem equivalent (w : Prop) : principal «rabban-shimon-b-gamliel-(ii)» w True False ↔ principal «rabban-shimon-b-gamliel-(ii)» w False True := by
  simp [principal]

end Talmud.EmergencyCollection
