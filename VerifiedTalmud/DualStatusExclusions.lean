import VerifiedTalmud.Catalog

namespace Talmud.DualStatusExclusions
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:2:1.
MODELING: Limit the comparison to the two named special categories under otherwise common prerequisites. The alternatives for ordinary cases are left unspecified. -/

def liability (p : Person) (son : Prop) (mixed : Prop) := p=«rabbi-yohanan-b-berokah» ∧ (son ∨ mixed)

def familyOnly (son : Prop) := son

def statusOnly (mixed : Prop) := mixed

theorem independentCases (son : Prop) (mixed : Prop) : (liability «rabbi-yohanan-b-berokah» son mixed ∧ ¬familyOnly son ↔ mixed ∧ ¬son) ∧ (liability «rabbi-yohanan-b-berokah» son mixed ∧ ¬statusOnly mixed ↔ son ∧ ¬mixed) := by
  unfold liability familyOnly statusOnly at *
  grind

theorem insufficientClassification  : liability «rabbi-yohanan-b-berokah» True False ∧ liability «rabbi-yohanan-b-berokah» False True ∧ ¬liability «rabbi-yohanan-b-berokah» False False := by
  unfold liability at *
  grind

end Talmud.DualStatusExclusions
