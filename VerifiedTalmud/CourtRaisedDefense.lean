import VerifiedTalmud.Catalog

namespace Talmud.CourtRaisedDefense
open Catalog

/- SOURCE: Sanhedrin 29a:32–33.
MODELING: Use Smalai's example in the transmission by Samuel bar Nahman. Distinguish existence of a possible argument from its being offered by the party or the court. -/

def caseRule (p : Person) (available : Prop) (pleaded : Prop) (raised : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ available ∧ ¬pleaded ∧ ¬raised

def substitution (available : Prop) (pleaded : Prop) (raised : Prop) := available ∧ ¬pleaded → raised

theorem omittedArgument (available : Prop) (pleaded : Prop) (raised : Prop) : caseRule «rabbi-shmuel-b-nahmani» available pleaded raised → ¬substitution available pleaded raised := by
  unfold caseRule substitution at *
  grind

theorem whetherSilenceImpliesWeakness (available : Prop) (pleaded : Prop) (raised : Prop) : caseRule «rabbi-shmuel-b-nahmani» available pleaded raised → ¬(¬pleaded ∧ ¬raised → ¬available) := by
  unfold caseRule at *
  grind

end Talmud.CourtRaisedDefense
