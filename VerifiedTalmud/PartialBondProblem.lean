import VerifiedTalmud.Catalog

namespace Talmud.PartialBondProblem
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:2:5.
MODELING: Contrast a complete or absent bond with the proposed partial one. Treat the final exemption of the co-wife as an additional required explanation, not an instance of either binary branch. -/

def binary (acquired : Prop) (firstAllowed : Prop) (secondAllowed : Prop) := (acquired → firstAllowed ∧ secondAllowed) ∧ (¬acquired → ¬firstAllowed ∧ secondAllowed)

def report (p : Person) (firstAllowed : Prop) (secondAllowed : Prop) := p=«rav-sheshet» ∧ ¬firstAllowed ∧ ¬secondAllowed

def revised (acquired : Prop) (firstAllowed : Prop) (secondAllowed : Prop) (partialBond : Prop) (exempted : Prop) := (¬partialBond → ((acquired → firstAllowed) ∧ secondAllowed)) ∧ (partialBond → (secondAllowed ↔ ¬exempted))

theorem commonObstacle (acquired : Prop) (firstAllowed : Prop) (secondAllowed : Prop) : binary acquired firstAllowed secondAllowed → secondAllowed ∧ ¬report «rav-sheshet» firstAllowed secondAllowed := by
  unfold binary report at *
  grind

theorem costOfARevisedAccount (acquired : Prop) (firstAllowed : Prop) (secondAllowed : Prop) (partialBond : Prop) (exempted : Prop) : report «rav-sheshet» firstAllowed secondAllowed → (revised acquired firstAllowed secondAllowed partialBond exempted ↔ partialBond ∧ exempted) := by
  unfold report revised at *
  grind

end Talmud.PartialBondProblem
