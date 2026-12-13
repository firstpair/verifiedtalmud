import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalDivorceList
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:3.
MODELING: Model the cited list of exceptions requiring a document and Akiva's additions. Leave the subsequent application to ignorance separate. -/

def basic (married : Prop) := married

def added (p : Person) (married : Prop) (sister : Prop) (brothersWife : Prop) := p=Person.akiva ∧ (married ∨ sister ∨ brothersWife)

theorem extentOfAdditions (married : Prop) (sister : Prop) (brothersWife : Prop) : ¬(added Person.akiva married sister brothersWife ↔ basic married) ↔ ¬married ∧ (sister ∨ brothersWife) := by
  unfold basic added at *
  grind

theorem removingOneGround (married : Prop) (sister : Prop) (brothersWife : Prop) : (added Person.akiva married sister brothersWife ↔ added Person.akiva married False brothersWife) ↔ ¬sister ∨ married ∨ brothersWife := by
  unfold added at *
  grind

end Talmud.ExceptionalDivorceList
