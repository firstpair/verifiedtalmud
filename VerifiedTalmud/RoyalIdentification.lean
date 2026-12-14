import VerifiedTalmud.Catalog

namespace Talmud.RoyalIdentification
open Catalog

/- SOURCE: Sanhedrin 104a:8–9.
MODELING: Contrast the two inferences about the same object. Assume the scriptural sign follows from the proposed identification and that royal honor suffices to explain preservation. Cherished denotes a personal attachment. -/

def sign (p : Person) (royal : Prop) (unburied : Prop) := p=«jehoiakim» ∧ (royal → unburied)

def care (royal : Prop) (cherished : Prop) := royal ∨ cherished

theorem underdetermination (unburied : Prop) : unburied → sign «jehoiakim» True unburied ∧ care True False ∧ sign «jehoiakim» False unburied ∧ care False True := by
  unfold sign care at *
  grind

theorem missingPremise (royal : Prop) (unburied : Prop) (cherished : Prop) : sign «jehoiakim» royal unburied → care royal cherished → ¬cherished → royal ∧ unburied := by
  unfold sign care at *
  grind

end Talmud.RoyalIdentification
