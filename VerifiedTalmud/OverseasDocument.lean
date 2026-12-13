import VerifiedTalmud.Catalog

namespace Talmud.OverseasDocument
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:2.
MODELING: Test the objection to Shmuel's possible overseas divorce explanation in the betrothal case. Allow the suggested exception provisionally without resolving the later priesthood objection. -/

def hypothesis (p : Person) (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) := p=«shmuel-(amora)» ∧ possible ∧ (betrothal ∧ ¬exception → ¬returnAllowed)

theorem escapeClause (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) : possible → betrothal → returnAllowed → (hypothesis «shmuel-(amora)» possible exception returnAllowed betrothal ↔ exception) := by
  unfold hypothesis at *
  grind

theorem limitsOfRescue (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) : hypothesis «shmuel-(amora)» possible exception returnAllowed betrothal → ¬exception → returnAllowed → ¬betrothal := by
  unfold hypothesis at *
  grind

end Talmud.OverseasDocument
