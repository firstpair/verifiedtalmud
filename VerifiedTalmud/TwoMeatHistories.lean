import VerifiedTalmud.Catalog

namespace Talmud.TwoMeatHistories
open Catalog

/- SOURCE: Chullin 17a:4.
MODELING: Akiva denies a historical ban on ordinary desired meat, while Yishmael denies an earlier permission for the other category. Keep those distinct subjects apart. -/

def akiva (p : Person) (desireBan : Prop) := p=Person.akiva ∧ ¬desireBan

def yishmael (p : Person) (priorPermission : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ¬priorPermission

theorem noFormalContradiction (desireBan : Prop) (priorPermission : Prop) : akiva Person.akiva desireBan → yishmael «rabbi-yishmael-b-elisha» priorPermission → (desireBan ↔ priorPermission) ∧ akiva Person.akiva False ∧ yishmael «rabbi-yishmael-b-elisha» False := by
  unfold akiva yishmael at *
  grind

theorem extraPremiseNeeded (desireBan : Prop) (priorPermission : Prop) : (desireBan ∨ priorPermission) ↔ ¬(akiva Person.akiva desireBan ∧ yishmael «rabbi-yishmael-b-elisha» priorPermission) := by
  unfold akiva yishmael at *
  grind

end Talmud.TwoMeatHistories
