import VerifiedTalmud.Catalog

namespace Talmud.ReservedForUnion
open Catalog

/- SOURCE: Yevamot 56b:17–18.
MODELING: Limit the contrast to otherwise qualified betrothals prior to union. The competing general principle is quoted here without assuming the continuation’s application. -/

def meir (p : Person) (qualified : Prop) (reserved : Prop) (caseEats : Prop) := p=«rabbi-meir» ∧ (caseEats ↔ qualified ∧ ¬reserved)

def alternative (qualified : Prop) (caseEats : Prop) := caseEats ↔ qualified

theorem commonOutcome (qualified : Prop) (reserved : Prop) (caseEats : Prop) : meir «rabbi-meir» qualified reserved caseEats → (alternative qualified caseEats ↔ ¬reserved ∨ ¬qualified) := by
  unfold meir alternative at *
  grind

theorem testingAPermission (qualified : Prop) (reserved : Prop) (caseEats : Prop) : caseEats → reserved → ¬meir «rabbi-meir» qualified reserved caseEats ∧ (alternative qualified caseEats → qualified) := by
  unfold meir alternative at *
  grind

end Talmud.ReservedForUnion
